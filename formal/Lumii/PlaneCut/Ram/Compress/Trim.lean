import Lumii.PlaneCut.Ram.Compress.Half

/-! Shorten the root summary in place, keeping only the current count and cap. -/

namespace Lumii.PlaneCut.Ram.Compress
noncomputable section
open Input Rewrite Pad

private def trimGate : Rule Bool :=
  let cap : Expr 2 := .load 0
  let n : Expr 2 := .load 1
  ⟨2,0,0,0,.test (n.weak cap) (.send false ⟨[n],[],[],[]⟩)
    (.send true ⟨[n,n.div (.add .one .one),cap],[],[],[]⟩)⟩

private theorem trimGate_eval (n cap : ℝ) :
    trimGate.eval ⟨[n,cap],[],[],[]⟩ =
      if n ≤ cap then (false,⟨[n],[],[],[]⟩)
      else (true,⟨[n,n/(1+1),cap],[],[],[]⟩) := by
  let x : Stacks := ⟨[n,cap],[],[],[]⟩
  have hg : (1 ≤ ((Expr.load (1 : Fin 2)).weak (.load 0)).val (x.inputs 2)) ↔ n ≤ cap :=
    Expr.yes_weak ..
  change trimGate.eval x = _
  simp only [Rule.eval,trimGate,Tree.eval,hg]
  split <;> rfl

def trim (p : Part) : Part := Part.loop trimGate p

def trimCost (c : ℕ) : ℕ := trimGate.size+c+40

private theorem gate_width (c n : ℕ) :
    22+3*n+trimGate.size ≤ trimCost c*(n+1) := by
  have hn := Nat.mul_le_mul_right n (show 3 ≤ trimCost c by unfold trimCost; omega)
  rw [Nat.mul_add,Nat.mul_one]
  unfold trimCost at *
  omega

private theorem trim_stop (p : Part) (c : ℕ) (X : List Key) (cap : ℝ)
    (hc : (X.length:ℝ) ≤ cap) (s L A S : List ℝ) :
    (trim p).Runs ⟨(X.length:ℝ)::cap::s,flatten key3 X ++ L,A,S⟩
      ⟨(X.length:ℝ)::s,flatten key3 X ++ L,A,S⟩
      (trimCost c*(X.length+1+1))
      (trimCost c*(X.length+1+1)+s.length+L.length+A.length+S.length) := by
  have ht := Part.stop (g := trimGate) p ⟨s,flatten key3 X ++ L,A,S⟩
    (x := ⟨[(X.length:ℝ),cap],[],[],[]⟩) (y := ⟨[(X.length:ℝ)],[],[],[]⟩)
    ⟨rfl,rfl,rfl,rfl⟩ (by rw [trimGate_eval,ite_eq_left hc])
  have hw := gate_width c X.length
  rw [Nat.mul_add,Nat.mul_one]
  refine ht.mono (by omega) ?_
  simp only [Quad.join,Quad.size,List.length_append,List.length_cons,List.length_nil,flatten_length]
  omega

theorem trim_run {C : Reduce.Catalogue Key} {M : Reduce.Machine C} {p : Part} {c : ℕ}
    (hp : Halves M p c) (a h : ℕ) (ha : C.limit ≤ 2^a) (X : List Key)
    (hx : X.length = 2^h) (s L A S : List ℝ) :
    let r := M.trim a h X
    (trim p).Runs ⟨(X.length:ℝ)::((2^a:ℕ):ℝ)::s,flatten key3 X ++ L,A,S⟩
      ⟨(r.out.length:ℝ)::s,flatten key3 r.out ++ L,A,S⟩
      (trimCost c*(X.length+r.spent+1))
      (trimCost c*(X.length+r.space+1)+s.length+L.length+A.length+S.length) := by
  let cap : ℝ := ((2^a:ℕ):ℝ)
  have hc : c ≤ trimCost c := by unfold trimCost; omega
  have hg : trimGate.size ≤ trimCost c := by unfold trimCost; omega
  induction h generalizing X with
  | zero =>
    have hcap : (X.length:ℝ) ≤ cap := by
      rw [hx,show cap = ((2^a:ℕ):ℝ) from rfl]
      exact_mod_cast (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.zero_le a))
    exact trim_stop p c X cap hcap s L A S
  | succ h ih =>
    by_cases hstop : h < a
    · have hcap : (X.length:ℝ) ≤ cap := by
        rw [hx,show cap = ((2^a:ℕ):ℝ) from rfl]
        exact_mod_cast (Nat.pow_le_pow_right (by decide : 0 < 2) hstop)
      simpa only [Reduce.Machine.trim,ite_eq_left hstop] using trim_stop p c X cap hcap s L A S
    · let m : ℕ := 2^h
      let Y := (M.half X).1
      let d := (M.half X).2
      let r := M.trim a h Y
      have hcap : ¬ (X.length:ℝ) ≤ cap := by
        rw [hx,show cap = ((2^a:ℕ):ℝ) from rfl]
        apply not_le.mpr
        exact_mod_cast (Nat.pow_lt_pow_right (by decide : 1 < 2) (show a < h+1 by omega))
      have hm : 0 < m := by dsimp [m]; positivity
      have hx' : X.length = 2*m := by rw [hx,pow_succ,Nat.mul_comm]
      have hlim : C.limit ≤ m :=
        ha.trans (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_not_gt hstop))
      have hy : Y.length = m := half_length M X m hx' hlim
      have hhalf : (X.length:ℝ)/(1+1) = (m:ℝ) := by
        rw [hx',Nat.cast_mul,Nat.cast_ofNat]
        ring
      have hb := hp X m hx' hm hlim ((m:ℝ)::cap::s) L A S
      have ht := ih Y hy
      change (trim p).Runs ⟨(Y.length:ℝ)::cap::s,flatten key3 Y ++ L,A,S⟩
        ⟨(r.out.length:ℝ)::s,flatten key3 r.out ++ L,A,S⟩
        (trimCost c*(Y.length+r.spent+1))
        (trimCost c*(Y.length+r.space+1)+s.length+L.length+A.length+S.length) at ht
      rw [hy] at ht
      have hrun := Part.next (g := trimGate) (x := ⟨[(X.length:ℝ),cap],[],[],[]⟩)
        (y := ⟨[(X.length:ℝ),(m:ℝ),cap],[],[],[]⟩)
        (s := ⟨s,flatten key3 X ++ L,A,S⟩)
        ⟨rfl,rfl,rfl,rfl⟩ (by rw [trimGate_eval,ite_eq_right hcap,hhalf]) hb ht
      simp only [Reduce.Machine.trim,ite_eq_right hstop]
      change (trim p).Runs _ ⟨(r.out.length:ℝ)::s,flatten key3 r.out ++ L,A,S⟩
        (trimCost c*(X.length+(d+r.spent)+1))
        (trimCost c*(X.length+max d r.space+1)+s.length+L.length+A.length+S.length)
      refine hrun.mono ?_ ?_
      · have hd := Nat.mul_le_mul_right d hc
        have hn := Nat.mul_le_mul_left (trimCost c) (show m+1 ≤ X.length by omega)
        change trimGate.size+c*d+trimCost c*(m+r.spent+1) ≤ _
        simp only [Nat.mul_add,Nat.mul_one] at hn ⊢
        omega
      · have hw := gate_width c X.length
        have hd := Nat.mul_le_mul_right d hc
        have hp' := Nat.mul_le_mul_left (trimCost c) (le_max_left d r.space)
        have hb' := Nat.mul_le_mul_left (trimCost c)
          (show m+r.space+1 ≤ X.length+max d r.space+1 by omega)
        simp only [Quad.join,Quad.size,List.length_append,List.length_cons,List.length_nil,
          flatten_length,max_le_iff]
        change _ ∧ (c*d+3*X.length+(s.length+1+1)+L.length+A.length+S.length ≤ _) ∧ _
        simp only [Nat.mul_add,Nat.mul_one] at hw hb' ⊢
        omega

end
end Lumii.PlaneCut.Ram.Compress
