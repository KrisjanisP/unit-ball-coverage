import Lumii.PlaneCut.Ram.Pad
import Lumii.PlaneCut.Reduce.Stream

/-! Stream a binomial row on the data stack, leaving all caller tails intact. -/

namespace Lumii.PlaneCut.Ram.Halve
noncomputable section
open Input Rewrite Reduce

private def pascalInit : Rule Unit :=
  let m : Expr 3 := .load 1
  ⟨3,0,0,0,.send () ⟨[m.add .one,.load 2,m,.load 0,.zero,.one,.zero,.one],[],[],[]⟩⟩

private def pascalStep : Rule Unit :=
  let n : Expr 8 := .load 7
  let l : Expr 8 := .load 6
  let m : Expr 8 := .load 5
  let d : Expr 8 := .load 4
  let i : Expr 8 := .load 3
  let c : Expr 8 := .load 2
  let acc : Expr 8 := .load 1
  let power : Expr 8 := .load 0
  let two : Expr 8 := .add .one .one
  let x := (d.add (two.mul i)).sub m
  let f : Expr 8 := .le x.sq.sq (l.sq.mul l) .zero .one
  let j := i.add .one
  ⟨8,0,0,0,.send () ⟨[n,l,m,d,j,(c.mul (m.sub i)).div j,
    acc.add (c.mul f),two.mul power],[],[],[]⟩⟩

private def pascalFinish : Rule Unit :=
  ⟨7,0,0,0,.send () ⟨[((Expr.add .one .one).mul (.load 1)).div (.load 0)],[],[],[]⟩⟩

def pascalPart : Part :=
  ((Part.line pascalInit).seq (Part.line pascalStep).times).seq (Part.line pascalFinish)

private def binSum (l m : ℕ) (d : ℝ) (i : ℕ) : ℝ :=
  ∑ j ∈ Finset.range i, (m.choose j : ℝ) * fail l (d + 2 * (j : ℝ) - m)

private def frame (l m : ℕ) (d : ℝ) (i : ℕ) (s L A S : List ℝ) : Stacks :=
  ⟨(l:ℝ)::(m:ℝ)::d::(i:ℝ)::(m.choose i:ℝ)::binSum l m d i::(2:ℝ)^i::s,L,A,S⟩

private theorem pascalInit_run (l m : ℕ) (d : ℝ) (s L A S : List ℝ) :
    (Part.line pascalInit).Runs ⟨(l:ℝ)::(m:ℝ)::d::s,L,A,S⟩
      (Part.counted (m+1) (frame l m d 0 s L A S))
      (Part.line pascalInit).size (23+s.length+L.length+A.length+S.length+(Part.line pascalInit).size) := by
  have h := Part.line_run pascalInit ⟨[(l:ℝ),(m:ℝ),d],[],[],[]⟩
    ⟨[(m:ℝ)+1,(l:ℝ),(m:ℝ),d,0,1,0,1],[],[],[]⟩
    ⟨s,L,A,S⟩ ⟨rfl,rfl,rfl,rfl⟩ rfl
  simpa only [Quad.join,Quad.size,List.length_append,List.length_cons,List.length_nil,
    List.cons_append,List.nil_append,Part.counted,frame,binSum,Nat.cast_add,Nat.cast_one,
    Nat.cast_zero,Nat.choose_zero_right,Finset.range_zero,Finset.sum_empty,pow_zero] using
    h.mono le_rfl (by simp only [Quad.join,Quad.size,List.length_append,List.length_cons,
      List.length_nil]; omega)

private theorem pascalStep_eval (n l m : ℕ) (d : ℝ) (i : ℕ) (c acc power : ℝ) :
    pascalStep.eval ⟨[(n:ℝ),(l:ℝ),(m:ℝ),d,(i:ℝ),c,acc,power],[],[],[]⟩ =
      ((),⟨[(n:ℝ),(l:ℝ),(m:ℝ),d,(i:ℝ)+1,c*((m:ℝ)-i)/((i:ℝ)+1),
        acc+c*fail l (d+2*(i:ℝ)-m),2*power],[],[],[]⟩) := by
  let x := d + (1+1)*(i:ℝ) - m
  change ((),(⟨[(n:ℝ),(l:ℝ),(m:ℝ),d,(i:ℝ)+1,c*((m:ℝ)-i)/((i:ℝ)+1),
    acc+c*(if (x*x)*(x*x) ≤ (l:ℝ)*l*l then 0 else 1),(1+1)*power],[],[],[]⟩ : Stacks)) = _
  have hl : (l:ℝ)*l*l = (l:ℝ)^3 := by ring
  have hx : (x*x)*(x*x) = x^4 := by ring
  have hx' : x = d+2*(i:ℝ)-m := by norm_num [x]
  rw [hl,hx,hx',fail,show (1:ℝ)+1 = 2 by norm_num]
  by_cases h : (l:ℝ)^3 < (d+2*(i:ℝ)-m)^4
  · rw [ite_eq_right (not_le.mpr h),ite_eq_left h]
  · rw [ite_eq_left (le_of_not_gt h),ite_eq_right h]

private theorem pascalStep_run (n l m : ℕ) (d : ℝ) (i : ℕ) (hi : i ≤ m) (s L A S : List ℝ) :
    (Part.line pascalStep).Runs
      (Part.counted n (frame l m d i s L A S)) (Part.counted n (frame l m d (i+1) s L A S))
      (Part.line pascalStep).size (28+s.length+L.length+A.length+S.length+(Part.line pascalStep).size) := by
  have hc : (m.choose i:ℝ)*((m:ℝ)-i)/((i:ℝ)+1) = (m.choose (i+1):ℝ) := by
    apply (div_eq_iff (show (i:ℝ)+1 ≠ 0 by positivity)).2
    have h := congrArg (fun k : ℕ => (k:ℝ)) (Nat.choose_succ_right_eq m i)
    simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_sub hi] using h.symm
  have ha : binSum l m d i + (m.choose i:ℝ)*fail l (d+2*(i:ℝ)-m) =
      binSum l m d (i+1) := by rw [binSum,binSum,Finset.sum_range_succ]
  have hp : (2:ℝ)*2^i = 2^(i+1) := by rw [pow_succ,mul_comm]
  have h := Part.line_run pascalStep
    ⟨[(n:ℝ),(l:ℝ),(m:ℝ),d,(i:ℝ),(m.choose i:ℝ),binSum l m d i,(2:ℝ)^i],[],[],[]⟩
    ⟨[(n:ℝ),(l:ℝ),(m:ℝ),d,((i+1:ℕ):ℝ),(m.choose (i+1):ℝ),
      binSum l m d (i+1),(2:ℝ)^(i+1)],[],[],[]⟩
    ⟨s,L,A,S⟩ ⟨rfl,rfl,rfl,rfl⟩ (by rw [pascalStep_eval,hc,ha,hp,Nat.cast_add,Nat.cast_one])
  refine h.mono le_rfl ?_
  simp only [Quad.join,Quad.size,List.length_append,List.length_cons,List.length_nil]
  omega

private theorem pascalLoop_run (l m : ℕ) (d : ℝ) (r i : ℕ) (hi : i+r = m+1) (s L A S : List ℝ) :
    let p := (Part.line pascalStep).times
    p.Runs (Part.counted r (frame l m d i s L A S)) (frame l m d (m+1) s L A S)
      (p.size*r+Part.countGate.size) (28+s.length+L.length+A.length+S.length+p.size) := by
  let p := (Part.line pascalStep).times
  have hs : p.size = Part.countGate.size + (Part.line pascalStep).size := rfl
  change p.Runs (Part.counted r (frame l m d i s L A S)) (frame l m d (m+1) s L A S)
    (p.size*r+Part.countGate.size) (28+s.length+L.length+A.length+S.length+p.size)
  induction r generalizing i with
  | zero =>
    have he : i = m+1 := by omega
    subst i
    have h := Part.zero_times (Part.line pascalStep) (frame l m d (m+1) s L A S)
    refine h.mono (by simp) ?_
    simp only [frame,Quad.size,List.length_cons]
    omega
  | succ r ih =>
    have hb := pascalStep_run r l m d i (by omega) s L A S
    have ht := ih (i+1) (by omega)
    have h := Part.succ_times r hb ht
    refine h.mono ?_ ?_
    · rw [Nat.mul_succ]
      omega
    · simp only [frame,Quad.size,List.length_cons,max_le_iff]
      change _ ∧ _ ∧ _ ≤ 28+s.length+L.length+A.length+S.length+p.size
      constructor
      · omega
      · exact ⟨by omega,le_rfl⟩

private theorem pascalFinish_run (l m : ℕ) (d : ℝ) (s L A S : List ℝ) :
    (Part.line pascalFinish).Runs (frame l m d (m+1) s L A S) ⟨streamed l m d::s,L,A,S⟩
      (Part.line pascalFinish).size (27+s.length+L.length+A.length+S.length+(Part.line pascalFinish).size) := by
  have he : (1+1)*binSum l m d (m+1)/(2:ℝ)^(m+1) = streamed l m d := by
    rw [streamed_eq_pascal,pascal,pow_succ]
    unfold binSum
    have hp : (2:ℝ)^m ≠ 0 := by positivity
    field_simp
    ring
  have h := Part.line_run pascalFinish
    ⟨[(l:ℝ),(m:ℝ),d,((m+1:ℕ):ℝ),(m.choose (m+1):ℝ),
      binSum l m d (m+1),(2:ℝ)^(m+1)],[],[],[]⟩
    ⟨[streamed l m d],[],[],[]⟩ ⟨s,L,A,S⟩ ⟨rfl,rfl,rfl,rfl⟩ (by
      change ((),(⟨[(1+1)*binSum l m d (m+1)/(2:ℝ)^(m+1)],[],[],[]⟩ : Stacks)) = _
      rw [he])
  refine h.mono le_rfl ?_
  simp only [Quad.join,Quad.size,List.length_append,List.length_cons,List.length_nil]
  omega

theorem pascal_run (l m : ℕ) (d : ℝ) (s L A S : List ℝ) :
    pascalPart.Runs ⟨(l:ℝ)::(m:ℝ)::d::s,L,A,S⟩ ⟨streamed l m d::s,L,A,S⟩
      (pascalPart.size*(m+2)) (32+s.length+L.length+A.length+S.length+pascalPart.size) := by
  let a := (Part.line pascalInit).size
  let b := (Part.line pascalStep).times.size
  let c := (Part.line pascalFinish).size
  have hs : pascalPart.size = a+b+c := rfl
  have hb : Part.countGate.size ≤ b := by
    change Part.countGate.size ≤ Part.countGate.size+(Part.line pascalStep).size
    omega
  have h₀ := pascalInit_run l m d s L A S
  have h₁ := pascalLoop_run l m d (m+1) 0 (Nat.zero_add _) s L A S
  have h₂ := pascalFinish_run l m d s L A S
  refine ((h₀.join h₁).join h₂).mono ?_ ?_
  · change a+(b*(m+1)+Part.countGate.size)+c ≤ pascalPart.size*(m+2)
    rw [hs,Nat.add_mul,Nat.add_mul]
    apply Nat.add_le_add _ (Nat.le_mul_of_pos_right c (by omega))
    apply Nat.add_le_add (Nat.le_mul_of_pos_right a (by omega))
    rw [show m+2 = (m+1)+1 by omega,Nat.mul_succ]
    exact Nat.add_le_add_left hb _
  · simp only [max_le_iff]
    change ((23+s.length+L.length+A.length+S.length+a ≤ _) ∧
      (28+s.length+L.length+A.length+S.length+b ≤ _)) ∧
      (27+s.length+L.length+A.length+S.length+c ≤ _)
    rw [hs]
    omega

end
end Lumii.PlaneCut.Ram.Halve
