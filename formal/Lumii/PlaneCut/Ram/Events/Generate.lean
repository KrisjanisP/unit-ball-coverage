import Lumii.PlaneCut.Ram.Events.Pair

/-!
Use the count to reverse rows, then restore them while emitting contacts.
Each iteration consumes just one row; no sentinel values are needed.
-/

namespace Lumii.PlaneCut.Ram.Events
noncomputable section
open Input Direct Rewrite Rewrite.Quad TapeSort

def reverseRows : Rule Unit :=
  ⟨1,0,0,5,.send () ⟨[.load 5],[],[.load 4,.load 3,.load 2,.load 1,.load 0],[]⟩⟩

theorem reverse_run (X : List Row) (s L A S : List ℝ) :
    (Part.pass reverseRows).Runs ⟨(X.length:ℝ)::s,L,A,flatten rowWords X ++ S⟩
      ⟨s,L,flatten rowWords X.reverse ++ A,S⟩
      ((Part.pass reverseRows).size*(X.length+1))
      (21+10*X.length+s.length+L.length+A.length+S.length+(Part.pass reverseRows).size) := by
  let f : Row → Stacks := fun r => ⟨[],[],[],List.ofFn (rowWords r)⟩
  let g : Row → Stacks := fun r => ⟨[],[],List.ofFn (rowWords r),[]⟩
  have h : Part.Moves reverseRows f g := ⟨by intros; rfl,by intros; exact ⟨rfl,rfl,rfl,rfl⟩,
    by intros; rfl⟩
  have hn (Y : List Row) : Y.flatMap (fun _ => ([] : List ℝ)) = [] :=
    List.flatMap_eq_nil_iff.mpr (by simp)
  have hr := Part.pass_run h X ⟨s,L,A,S⟩
  have he : batch f X = ⟨[],[],[],flatten rowWords X⟩ := by simp only [f,batch,hn,flatten]
  have hg : batch g X.reverse = ⟨[],[],flatten rowWords X.reverse,[]⟩ := by
    simp only [g,batch,hn,flatten]
  rw [he,hg] at hr
  refine hr.mono le_rfl ?_
  simp only [Quad.size,flatten_length,List.length_reverse,List.length_nil]; omega

def generate := (Part.line emitRule).times

theorem generate_run (z : Segment) (X : List Row) (e : ℝ) (s L A S : List ℝ) :
    let R := raw z X.reverse
    generate.Runs ⟨(X.length:ℝ)::e::(cut z ++ s),L,flatten rowWords X ++ A,S⟩
      ⟨(e+R.length)::(cut z ++ s),flatten event6 R ++ L,A,flatten rowWords X.reverse ++ S⟩
      (generate.size*(X.length+1))
      (33+17*X.length+s.length+L.length+A.length+S.length+generate.size) := by
  have hg : generate.size = Part.countGate.size+(Part.line emitRule).size := rfl
  induction X generalizing e L S with
  | nil =>
    have h := Part.zero_times (Part.line emitRule) ⟨e::(cut z ++ s),L,A,S⟩
    simp only [List.reverse_nil,raw,List.flatMap_nil,List.length_nil,Nat.cast_zero,
      Nat.zero_add,add_zero,flatten,List.nil_append,Nat.mul_one]
    refine h.mono (by omega) ?_
    simp only [Quad.size,List.length_cons,cut,List.length_append,List.length_ofFn]
    omega
  | cons r X ih =>
    let E := records z r
    let U := raw z X.reverse
    have hr : raw z (r::X).reverse = U ++ E := by
      simp only [U,E,raw,List.reverse_cons,List.flatMap_append,List.flatMap_cons,
        List.flatMap_nil,List.append_nil]
    have he : (records z r).length ≤ 2 := by
      rw [records,List.length_map,hits_eq]; exact (z.hits_spec r.key).2.2
    have ht := ih (e+E.length) (flatten event6 E ++ L) (List.ofFn (rowWords r) ++ S)
    have hb := emit_row X.length e z r s L (flatten rowWords X ++ A) S
    have hin : flatten rowWords (r::X) ++ A = List.ofFn (rowWords r) ++ (flatten rowWords X ++ A) :=
      List.append_assoc ..
    have hout : flatten rowWords (r::X).reverse ++ S =
        flatten rowWords X.reverse ++ (List.ofFn (rowWords r) ++ S) := by
      simp only [List.reverse_cons,flatten,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,
        List.append_nil,List.append_assoc]
    have hsum : e+((U++E).length:ℝ) = e+E.length+U.length := by
      rw [List.length_append,Nat.cast_add]; ac_rfl
    dsimp only
    rw [hr,hsum,flat_append,List.append_assoc (flatten event6 U),hin,hout,List.length_cons]
    have step := Part.succ_times (p := Part.line emitRule) X.length
      (x := ⟨e::(cut z ++ s),L,List.ofFn (rowWords r) ++ (flatten rowWords X ++ A),S⟩)
      (y := ⟨(e+E.length)::(cut z ++ s),flatten event6 E ++ L,flatten rowWords X ++ A,
        List.ofFn (rowWords r) ++ S⟩)
      hb ht
    refine step.mono ?_ ?_
    · rw [Nat.mul_succ generate.size (X.length+1)]; omega
    · simp only [Quad.size,cut,List.length_cons,List.length_append,List.length_ofFn,flatten_length,
        max_le_iff,E]
      omega

def start : Rule Unit :=
  ⟨1,0,0,0,.send () ⟨[.load 0,.load 0,.zero],[],[],[]⟩⟩

def produce := ((Part.line start).seq (Part.pass reverseRows)).seq generate

theorem produce_run (z : Segment) (X : List Row) (s L A S : List ℝ) :
    let R := raw z X
    produce.Runs ⟨(X.length:ℝ)::(cut z ++ s),L,A,flatten rowWords X ++ S⟩
      ⟨(R.length:ℝ)::(cut z ++ s),flatten event6 R ++ L,A,flatten rowWords X ++ S⟩
      (produce.size*(X.length+1))
      (33+17*X.length+s.length+L.length+A.length+S.length+produce.size) := by
  have ha := Part.line_run start ⟨[X.length],[],[],[]⟩ ⟨[X.length,X.length,0],[],[],[]⟩
    ⟨cut z ++ s,L,A,flatten rowWords X ++ S⟩ ⟨rfl,rfl,rfl,rfl⟩ rfl
  have hb := reverse_run X ((X.length:ℝ)::0::(cut z ++ s)) L A S
  have hc := generate_run z X.reverse 0 s L A S
  simp only [List.reverse_reverse,List.length_reverse,zero_add] at hc
  refine ((ha.join hb).join hc).mono ?_ ?_
  · simp only [produce,Part.seq,Nat.add_mul]
    rw [Nat.mul_succ (Part.line start).size]; omega
  · rw [join_size]
    simp only [produce,Part.seq,Quad.size,List.length_append,List.length_cons,
      List.length_nil,flatten_length,cut,List.length_ofFn,max_le_iff]
    omega

end
end Lumii.PlaneCut.Ram.Events
