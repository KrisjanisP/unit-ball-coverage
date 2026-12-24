import Lumii.PlaneCut.Ram.Pad

/-! Compute the compression cap and the initial scan counters. -/

namespace Lumii.PlaneCut.Ram.Compress
noncomputable section
open Input Rewrite

private def bump : Rule Unit :=
  ⟨1,0,0,0,.send () ⟨[.add (.load 0) .one],[],[],[]⟩⟩

private def powTwo : ℕ → Expr 8
  | 0 => .one
  | a+1 => .mul (powTwo a) (.add .one .one)

private theorem powTwo_val (a : ℕ) (v : Fin 8 → ℝ) :
    (powTwo a).val v = (2:ℝ)^a := by
  induction a with
  | zero => simp [powTwo,Expr.val]
  | succ a ih => norm_num [powTwo,Expr.val,ih,pow_succ]

private def pack (a : ℕ) : Rule Unit :=
  let x : Expr 8 := .load 0
  let m : Expr 8 := .load 2
  let sq := m.mul m
  let y := (powTwo a).mul (sq.mul sq)
  ⟨8,0,0,0,.send () ⟨[.one,x,y,.zero,.le x y x y,powTwo a],[],[],[]⟩⟩

private def padded (h : ℕ) : Stacks :=
  let k := h+1
  let c := Nat.clog 2 k
  let m := 2^c
  let r := m-k
  ⟨[(r:ℝ),(k-r:ℕ),r,k,c,m,k,((2^h:ℕ):ℝ)],[],[],[]⟩

private theorem pack_eval (a h : ℕ) :
    let b := a+4*Nat.clog 2 (h+1)
    (pack a).eval (padded h) =
      ((),⟨[1,((2^h:ℕ):ℝ),((2^b:ℕ):ℝ),0,((2^min h b:ℕ):ℝ),((2^a:ℕ):ℝ)],[],[],[]⟩) := by
  let c := Nat.clog 2 (h+1)
  let b := a+4*c
  let v := (padded h).inputs 8
  let x : ℝ := ((2^h:ℕ):ℝ)
  let m : ℝ := ((2^c:ℕ):ℝ)
  let y : ℝ := ((2^b:ℕ):ℝ)
  have hx : v 0 = x := rfl
  have hm : v 2 = m := rfl
  have hy : (2:ℝ)^a * (m*m*(m*m)) = y := by
    dsimp only [m,y,b]
    push_cast
    rw [pow_add,mul_comm 4 c,pow_mul]
    ring
  have hmin : (if x ≤ y then x else y) = ((2^min h b:ℕ):ℝ) := by
    rcases le_total h b with hh | hb
    · have hxy : x ≤ y := by
        dsimp only [x,y]
        exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) hh
      rw [min_eq_left hh,ite_eq_left hxy]
    · have hyx : y ≤ x := by
        dsimp only [x,y]
        exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) hb
      rw [min_eq_right hb]
      split
      · exact le_antisymm ‹x ≤ y› hyx
      · rfl
  let z := (powTwo a).val v * (v 2 * v 2 * (v 2 * v 2))
  change ((),(⟨[1,v 0,z,0,if v 0 ≤ z then v 0 else z,(powTwo a).val v],[],[],[]⟩ : Stacks)) =
    ((),⟨[1,x,y,0,((2^min h b:ℕ):ℝ),((2^a:ℕ):ℝ)],[],[],[]⟩)
  simp only [z,powTwo_val,hx,hm,hy,hmin,Nat.cast_pow,Nat.cast_ofNat]

def setup (a : ℕ) : Part :=
  ((Part.line bump).seq Pad.power).seq (Part.line (pack a))

theorem setup_run (a h : ℕ) (s L A S : List ℝ) :
    let b := a+4*Nat.clog 2 (h+1)
    (setup a).Runs ⟨(h:ℝ)::((2^h:ℕ):ℝ)::s,L,A,S⟩
      ⟨1::((2^h:ℕ):ℝ)::((2^b:ℕ):ℝ)::0::((2^min h b:ℕ):ℝ)::((2^a:ℕ):ℝ)::s,L,A,S⟩
      ((setup a).size*(h+3)) (35+s.length+L.length+A.length+S.length+(setup a).size) := by
  have h₀ := Part.line_run bump ⟨[(h:ℝ)],[],[],[]⟩ ⟨[((h+1:ℕ):ℝ)],[],[],[]⟩
    ⟨((2^h:ℕ):ℝ)::s,L,A,S⟩ ⟨rfl,rfl,rfl,rfl⟩ (by rw [Nat.cast_add,Nat.cast_one]; rfl)
  have h₁ := Pad.power_run (h+1) (Nat.succ_pos h) (((2^h:ℕ):ℝ)::s) L A S
  have h₂ := Part.line_run (pack a) (padded h) _ ⟨s,L,A,S⟩ ⟨rfl,rfl,rfl,rfl⟩ (pack_eval a h)
  refine ((h₀.join h₁).join h₂).mono ?_ ?_
  · have hc := Nat.clog_le_of_le_pow (Nat.lt_two_pow_self (n := h+1)).le
    have ht (n : ℕ) : n ≤ n*(h+3) := by
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left n (show 1 ≤ h+3 by omega)
    simp only [setup,Part.seq,Nat.add_mul]
    exact Nat.add_le_add
      (Nat.add_le_add (ht _) (Nat.mul_le_mul_left _ (by omega))) (ht _)
  · simp only [setup,Part.seq,Quad.join,Quad.size,padded,List.length_append,List.length_cons,
      List.length_nil,max_le_iff]
    omega

end
end Lumii.PlaneCut.Ram.Compress
