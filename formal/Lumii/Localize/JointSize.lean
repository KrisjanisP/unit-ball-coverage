import Mathlib

namespace Lumii.Localize

/-- Either the joint target is linear, or repeated grids attain it up to
a dimension-dependent factor while respecting both caps. -/
theorem joint_size (D N K b : ℕ) (hD : 2 ≤ D) (hN : 0 < N) (hK : K ≤ N) :
    let T := N + min b (N * K^(D-1))
    let C := 2*(4*D)^D
    T ≤ C*N ∨ ∃ m t r : ℕ, 0 < m ∧ 0 < t ∧ t*(2*D*m) + r = N ∧
      2*D*m ≤ K ∧ t*(2*D*m)^D ≤ b ∧ T ≤ C*(t*m^D) := by
  intro T C
  have hd : 0 < D := by omega
  have hpow (x : ℕ) : x^D = x * x^(D-1) := by
    rw [← Nat.pow_succ', Nat.succ_eq_add_one, Nat.sub_add_cancel hd]
  let P := fun k : ℕ => 2*D*k ≤ K ∧ N*(2*D*k)^(D-1) ≤ b
  -- Failure at size k bounds the target using any larger block length x.
  have hbound (k x t : ℕ) (hk : ¬ P k) (hle : 2*D*k ≤ x) (hx : 0 < x)
      (hfill : N ≤ t*x) : T ≤ 2*(t*x^D) := by
    have hmin : min b (N*K^(D-1)) ≤ N*x^(D-1) := by
      by_cases h : 2*D*k ≤ K
      · have hb : b < N*(2*D*k)^(D-1) := Nat.not_le.mp fun he => hk ⟨h,he⟩
        exact (min_le_left _ _).trans
          (hb.le.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hle _)))
      · have hKx := (Nat.not_le.mp h).le.trans hle
        exact (min_le_right _ _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hKx _))
    calc
      T ≤ 2*(N*x^(D-1)) := by
        rw [two_mul]
        exact add_le_add (Nat.le_mul_of_pos_right _ (Nat.pow_pos hx)) hmin
      _ ≤ 2*(t*x^D) := by
        rw [hpow x, ← mul_assoc t]
        exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hfill)
  by_cases h1 : P 1
  · let m := Nat.findGreatest P N
    have hm : 1 ≤ m := Nat.le_findGreatest hN h1
    have hp : P m := Nat.findGreatest_spec hN h1
    have hnext : ¬ P (m+1) := by
      intro hk
      have hcap : m+1 ≤ N :=
        (Nat.le_mul_of_pos_left _ (by positivity)).trans (hk.1.trans hK)
      exact Nat.findGreatest_is_greatest (Nat.lt_succ_self m) hcap hk
    let s := 2*D*m
    let t := N / s
    have hs : 0 < s := by unfold s; positivity
    have ht : 0 < t := Nat.div_pos (hp.1.trans hK) hs
    have hsplit : t*s + N%s = N := Nat.div_add_mod' N s
    refine Or.inr ⟨m,t,N%s,hm,ht,hsplit,hp.1,?_,?_⟩
    · change t*s^D ≤ b
      rw [hpow s, ← mul_assoc]
      exact (Nat.mul_le_mul_right _ (Nat.div_mul_le_self N s)).trans hp.2
    · have hstep : 2*D*(m+1) ≤ 2*s := by
        calc
          2*D*(m+1) ≤ 2*D*(2*m) := Nat.mul_le_mul_left _ (by omega)
          _ = 2*s := by unfold s; ring
      have hfill : N ≤ t*(2*s) := by
        have hr := Nat.mod_lt N hs
        have hst := Nat.le_mul_of_pos_left s ht
        rw [mul_left_comm t]
        omega
      calc
        T ≤ 2*(t*(2*s)^D) := hbound (m+1) (2*s) t hnext hstep (by positivity) hfill
        _ = C*(t*m^D) := by
          rw [show 2*s = 4*D*m by unfold s; ring, Nat.mul_pow]
          unfold C
          ring
  · left
    have hx : 0 < 4*D := by positivity
    have h := hbound 1 (4*D) N h1 (by omega) hx (Nat.le_mul_of_pos_right _ hx)
    exact h.trans_eq (by unfold C; ring)

end Lumii.Localize
