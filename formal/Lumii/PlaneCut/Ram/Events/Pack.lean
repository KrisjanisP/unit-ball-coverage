import Lumii.PlaneCut.Ram.Events.Buckets

/-!
Group the reversed tape by examining a single header. The case of an
empty suffix is distinguished by its zero count, even if its high
endpoint happens to coincide with the new event.
-/

namespace Lumii.PlaneCut.Ram.Events
noncomputable section
open Input Direct Rewrite Sweep TapeSort

def insert : Rule Unit :=
  let t : Expr 10 := .load 5
  let n : Expr 10 := .load 7
  let u : Expr 10 := .load 8
  let y : Expr 10 := .load 9
  let v : Expr 10 := .div (.add t u) (.add .one .one)
  let R : List (Expr 10) := [.load 4,.load 3,.load 2,.load 1,.load 0]
  ⟨1,3,6,0,.test ((.strict .zero n : Expr 10).both ((t.weak u).both (u.weak t)))
    (.send () ⟨[.load 6],.add n .one::u::y::R,[],[]⟩)
    (.send () ⟨[.load 6],.one::t::v::(R++[n,u,y]),[],[]⟩)⟩

private def before (i n : ℕ) (u y : ℝ) (p : ℝ × Row) : Stacks :=
  ⟨[i],[n,u,y],List.ofFn (event6 p),[]⟩

private theorem insert_eq (i n : ℕ) (u y t : ℝ) (r : Row) :
    insert.eval (before i n u y (t,r)) =
      ((),⟨[i],if 0 < n ∧ t = u then
          ((n+1:ℕ):ℝ)::u::y::List.ofFn (rowWords r)
        else 1::t::mid t u::(List.ofFn (rowWords r) ++ [(n:ℝ),u,y]),[],[]⟩) := by
  have hg (a b c : Expr 10) (v : Fin 10 → ℝ) :
      1 ≤ ((Expr.strict .zero a).both ((b.weak c).both (c.weak b))).val v ↔
        0 < a.val v ∧ b.val v = c.val v := by
    change Expr.yes _ _ ↔ _
    rw [Expr.yes_both,Expr.yes_strict,Expr.yes_both,Expr.yes_weak,Expr.yes_weak,le_antisymm_iff]
    rfl
  simp only [Rule.eval,insert,Tree.eval,hg]
  have hc : (0 < (n:ℝ) ∧ t = u) ↔ (0 < n ∧ t = u) := by simp
  split
  · rename_i h
    rw [ite_eq_left (hc.mp h),Nat.cast_succ]; rfl
  · rename_i h
    rw [ite_eq_right (h ∘ hc.mpr),mid,← one_add_one_eq_two]; rfl

private theorem insert_header (i n : ℕ) (u y t : ℝ) (r : Row) (s L A S : List ℝ) :
    let hdr := if 0 < n ∧ t = u then
        ((n+1:ℕ):ℝ)::u::y::List.ofFn (rowWords r)
      else 1::t::mid t u::(List.ofFn (rowWords r) ++ [(n:ℝ),u,y])
    (Part.line insert).Runs
      ⟨(i:ℝ)::s,(n:ℝ)::u::y::L,List.ofFn (event6 (t,r)) ++ A,S⟩
      ⟨(i:ℝ)::s,hdr ++ L,A,S⟩
      (Part.line insert).size (30+s.length+L.length+A.length+S.length+(Part.line insert).size) := by
  have h := Part.line_run insert _ _ ⟨s,L,A,S⟩ ⟨rfl,rfl,rfl,rfl⟩ (insert_eq i n u y t r)
  refine h.mono le_rfl ?_
  rw [Quad.join_size]
  simp only [before,Quad.size,List.length_cons,List.length_ofFn,List.length_nil]
  omega

theorem insert_run (hi : ℝ) (X : List (ℝ × Row)) (p : ℝ × Row) (i : ℕ) (s L A S : List ℝ) :
    (Part.line insert).Runs
      ⟨(i:ℝ)::s,buckets hi (packStream X) ++ L,List.ofFn (event6 p) ++ A,S⟩
      ⟨(i:ℝ)::s,buckets hi (packStream (p::X)) ++ L,A,S⟩ (Part.line insert).size
      (30+s.length+(buckets hi (packStream X) ++ L).length+A.length+S.length+
        (Part.line insert).size) := by
  obtain ⟨t,r⟩ := p
  have hf := pack_filled X
  rw [packStream]
  cases he : packStream X with
  | nil =>
    have h := insert_header i 0 hi hi t r s L A S
    simp only [lt_self_iff_false,false_and,ite_false,Nat.cast_zero] at h
    simp only [buckets,first,List.head?_nil,Option.map_none,Option.getD_none,List.length_cons,
      List.length_nil,Nat.zero_add,Nat.cast_one,flatten,List.flatMap_cons,List.flatMap_nil,
      List.append_nil]
    refine h.mono le_rfl ?_
    simp only [List.length_append,List.length_cons,List.length_nil]; omega
  | cons g G =>
    obtain ⟨u,Y⟩ := g
    rw [he] at hf
    have hn : 0 < Y.length := List.length_pos_of_ne_nil (hf (u,Y) (by simp))
    have h := insert_header i Y.length u (mid u (first hi G)) t r s
      (flatten rowWords Y ++ (buckets hi G ++ L)) A S
    have hb : (first hi ((u,Y)::G)) = u := rfl
    dsimp only
    by_cases ht : t = u
    · rw [ite_eq_left ⟨hn,ht⟩] at h
      rw [ite_eq_left ht]
      simp only [buckets,List.length_cons,List.append_assoc,List.cons_append]
      have hY : flatten rowWords (r::Y) = List.ofFn (rowWords r) ++ flatten rowWords Y := rfl
      rw [hY,List.append_assoc]
      refine h.mono le_rfl ?_
      omega
    · rw [ite_eq_right (fun hs => ht hs.2)] at h
      rw [ite_eq_right ht]
      simp only [buckets,hb,List.append_assoc,List.cons_append,List.length_cons,List.length_nil,
        Nat.zero_add,Nat.cast_one,show flatten rowWords [r] = List.ofFn (rowWords r) by simp [flatten]]
      refine h.mono le_rfl ?_
      omega

def pack := (Part.line insert).times

private theorem pack_from (hi : ℝ) (X Y : List (ℝ × Row)) (s L A S : List ℝ) :
    pack.Runs
      ⟨(X.length:ℝ)::s,buckets hi (packStream Y) ++ L,flatten event6 X ++ A,S⟩
      ⟨s,buckets hi (packStream (X.reverse ++ Y)) ++ L,A,S⟩ (pack.size*(X.length+1))
      (33+8*(X.length+Y.length)+s.length+L.length+A.length+S.length+pack.size) := by
  have hl : pack.size = Part.countGate.size+(Part.line insert).size := rfl
  have hw := bucket_bound hi Y
  induction X generalizing Y with
  | nil =>
    have h := Part.zero_times (Part.line insert) ⟨s,buckets hi (packStream Y) ++ L,A,S⟩
    simp only [List.length_nil,List.reverse_nil,List.nil_append,flat_nil,Nat.zero_add,Nat.mul_one]
    refine h.mono (by omega) ?_
    simp only [Quad.size,List.length_append]; omega
  | cons p X ih =>
    have hb := insert_run hi Y p X.length s L (flatten event6 X ++ A) S
    have ht := ih (p::Y) (bucket_bound hi _)
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,flat_cons,List.append_assoc,
      List.length_cons]
    have hs := Part.succ_times (p := Part.line insert) X.length
      (x := ⟨s,buckets hi (packStream Y) ++ L,List.ofFn (event6 p) ++ (flatten event6 X ++ A),S⟩)
      (y := ⟨s,buckets hi (packStream (p::Y)) ++ L,flatten event6 X ++ A,S⟩)
      hb ht
    refine hs.mono ?_ ?_
    · rw [Nat.mul_succ pack.size (X.length+1)]; omega
    · simp only [Quad.size,List.length_append,List.length_cons,List.length_ofFn,flatten_length,
        max_le_iff]
      omega

theorem pack_run (hi : ℝ) (X : List (ℝ × Row)) (s L A S : List ℝ) :
    pack.Runs ⟨(X.length:ℝ)::s,[0,hi,hi] ++ L,flatten event6 X.reverse ++ A,S⟩
      ⟨s,buckets hi (packStream X) ++ L,A,S⟩ (pack.size*(X.length+1))
      (33+8*X.length+s.length+L.length+A.length+S.length+pack.size) := by
  have h := pack_from hi X.reverse [] s L A S
  simp only [List.length_reverse,List.reverse_reverse,List.append_nil,List.length_nil,Nat.add_zero] at h
  exact h

end
end Lumii.PlaneCut.Ram.Events
