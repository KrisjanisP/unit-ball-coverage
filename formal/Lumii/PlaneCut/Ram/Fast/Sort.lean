import Lumii.PlaneCut.Ram.Fast.Base

/-!
Count the input rows, restore them as six-word records while squaring
their radii, then sort by the three key fields without moving the count
and zero beneath the sorter's two control words.
-/

namespace Lumii.PlaneCut.Ram.Fast
noncomputable section
open Input Rewrite Rewrite.Quad

private def saveSortCount : Rule Unit :=
  ⟨1,0,0,0,.send () ⟨[.load 0,.load 0,.zero,.load 0,.zero],[],[],[]⟩⟩

private theorem saveSortCount_run (n : ℝ) (A : List ℝ) :
    (Part.line saveSortCount).Runs ⟨[n],[],A,[]⟩ ⟨[n,n,0,n,0],[],A,[]⟩
      (Part.line saveSortCount).size (21+A.length+(Part.line saveSortCount).size) := by
  have h := Part.line_run saveSortCount ⟨[n],[],[],[]⟩ ⟨[n,n,0,n,0],[],[],[]⟩
    ⟨[],[],A,[]⟩ ⟨rfl,rfl,rfl,rfl⟩ rfl
  refine h.mono le_rfl ?_
  simp only [Quad.join,Quad.size,List.length_append,List.length_cons,List.length_nil]
  omega

private def squarePack : Rule Unit :=
  ⟨1,0,5,0,.send () ⟨[.load 5],
    [.load 0,.load 1,.mul (.load 2) (.load 2),.load 3,.load 4,.zero],[],[]⟩⟩

private theorem flat_empty {α : Type} (X : List α) :
    X.flatMap (fun _ => ([] : List ℝ)) = [] := List.flatMap_eq_nil_iff.mpr (by simp)

private theorem squarePack_run (X : List Row) (s : List ℝ) :
    (Part.pass squarePack).Runs
      ⟨(X.length:ℝ)::s,[],(flatten rowWords X).reverse,[]⟩
      ⟨s,flatten pack (X.map Radius.square),[],[]⟩
      ((Part.pass squarePack).size*(X.length+1))
      (21+11*X.length+s.length+(Part.pass squarePack).size) := by
  let f : Row → Stacks := fun r => ⟨[],[],(List.ofFn (rowWords r)).reverse,[]⟩
  let g : Row → Stacks := fun r => ⟨[],List.ofFn (pack (Radius.square r)),[],[]⟩
  have h : Part.Moves squarePack f g := by
    refine ⟨?_,?_,?_⟩
    · intros; rfl
    · intros; exact ⟨rfl,rfl,rfl,rfl⟩
    · intro n r
      change (((),⟨[(n:ℝ)],[r.key.1 0,r.key.1 1,r.key.2*r.key.2,r.inside,r.outside,0],
        [],[]⟩) : Unit × Stacks) =
        ((),⟨[(n:ℝ)],[r.key.1 0,r.key.1 1,r.key.2^2,r.inside,r.outside,0],[],[]⟩)
      rw [pow_two]
  have he : batch f X.reverse = ⟨[],[],(flatten rowWords X).reverse,[]⟩ := by
    simp only [f,batch,flat_empty,flatten,List.reverse_flatMap,Function.comp_def]
  have ht : batch g X = ⟨[],flatten pack (X.map Radius.square),[],[]⟩ := by
    simp only [g,batch,flat_empty,flatten,List.flatMap_map]
  have hr := Part.pass_run h X.reverse ⟨s,[],[],[]⟩
  rw [List.reverse_reverse,List.length_reverse,he,ht] at hr
  simp only [Quad.join,Part.counted,List.nil_append,List.append_nil] at hr
  refine hr.mono le_rfl ?_
  simp only [Quad.size,List.length_reverse,flatten_length,List.length_map,List.length_nil]
  omega

private theorem row_computes : TapeSort.Computes TapeSort.keyCmp pack rowLE := by
  intro r s
  simp only [TapeSort.keyCmp,Expr.yes_either,Expr.yes_both,Expr.yes_strict,Expr.yes_weak,
    Expr.val,rowLE,TapeSort.keyLE,decide_eq_true_eq]
  change (r.key.1 0 < s.key.1 0 ∨ (r.key.1 0 ≤ s.key.1 0 ∧ s.key.1 0 ≤ r.key.1 0) ∧
    (r.key.1 1 < s.key.1 1 ∨ (r.key.1 1 ≤ s.key.1 1 ∧ s.key.1 1 ≤ r.key.1 1) ∧
      r.key.2 ≤ s.key.2)) ↔ Listing.keyTuple r.key ≤ Listing.keyTuple s.key
  simp only [Listing.keyTuple,Prod.Lex.toLex_le_toLex,le_antisymm_iff]

def sortPart : Part :=
  ((Pad.count.seq (Part.line saveSortCount)).seq (Part.pass squarePack)).seq
    (TapeSort.part TapeSort.keyCmp)

def sortFactor : ℕ := 36+20*sortPart.size

private theorem sort_time_bound (n : ℕ) :
    13*n+2+(Part.line saveSortCount).size+
      (Part.pass squarePack).size*(n+1)+(TapeSort.part TapeSort.keyCmp).size*(TapeSort.bill n+1) ≤
      sortFactor*((n+1)*(Nat.clog 2 n+1)) := by
  let t := (n+1)*(Nat.clog 2 n+1)
  have ha : n+1 ≤ 20*t := by unfold t; nlinarith
  have hb : TapeSort.bill n+1 ≤ 20*t := by unfold TapeSort.bill t; nlinarith
  have hc : 13*n+2 ≤ Pad.count.size*(20*t) := by
    rw [show Pad.count.size = 14 from rfl]
    omega
  have hd : (Part.line saveSortCount).size ≤ (Part.line saveSortCount).size*(20*t) := by
    exact Nat.le_mul_of_pos_right _ (by omega)
  refine le_trans (b := sortPart.size*(20*t)) ?_ ?_
  · simp only [sortPart,Part.seq,Nat.add_mul]
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hc hd) (Nat.mul_le_mul_left _ ha))
      (Nat.mul_le_mul_left _ hb)
  · rw [← Nat.mul_assoc,Nat.mul_comm sortPart.size]
    exact Nat.mul_le_mul_right _ (Nat.le_add_left _ _)

theorem sort_run (L : List Row) :
    sortPart.Runs ⟨[],flatten rowWords L,[],[]⟩
      ⟨[(L.length:ℝ),0],flatten pack (ordered L),[],[]⟩
      (sortFactor*((L.length+1)*(Nat.clog 2 L.length+1))) (sortFactor*(L.length+1)) := by
  have h₀ := Pad.count_run L [] [] []
  have h₁ := saveSortCount_run L.length (flatten rowWords L).reverse
  have h₂ := squarePack_run L [(L.length:ℝ),0,(L.length:ℝ),0]
  have h₃ := TapeSort.sort_run row_computes (L.map Radius.square) [(L.length:ℝ),0] [] [] []
  simp only [List.append_nil,List.length_nil,Nat.add_zero] at h₀
  simp only [TapeSort.stack,List.append_nil,List.length_map] at h₃
  rw [← ordered] at h₃
  refine (((h₀.join h₁).join h₂).join h₃).mono (sort_time_bound _) ?_
  rw [sortFactor,Nat.add_mul,Nat.mul_succ (20*sortPart.size)]
  simp only [sortPart,Part.seq,List.length_cons,List.length_reverse,List.length_nil,
    flatten_length,max_le_iff]
  omega

end
end Lumii.PlaneCut.Ram.Fast
