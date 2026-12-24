import Lumii.Driver.OptimalPlane

/-! The elimination scan also works with no equations and when all
selected three-dimensional points lie on one line. -/

namespace MaxCover.Incidence

open Lumii Lumii.Driver Lumii.Reduction Lumii.Lens.Elimination

private theorem univ_optimal {D n : ℕ} (hd : 2 ≤ D) (p : Fin n → Fin D → ℤ)
    (hc : Lens.coplanar p Finset.univ) :
    let u := solve (points p) (fun i => decide (i ∈ (Finset.univ : Finset (Fin n))))
    u.1 ≠ 0 ∧ incident p u = Finset.univ ∧ Lens.incidence p = n ∧
      decision p (decide (D + 1 ≤ n)) := by
  intro u
  obtain ⟨⟨I, _, hI⟩, hmax⟩ := Lens.incidence_spec hd p
  have hle : Lens.incidence p ≤ n := by
    rw [← hI]
    simpa using Finset.card_le_univ I
  have hge : n ≤ Lens.incidence p := by
    simpa using hmax Finset.univ hc
  have hinc : Lens.incidence p = n := Nat.le_antisymm hle hge
  have hj : (Finset.univ : Finset (Fin n)).card = Lens.incidence p := by
    simpa using hinc.symm
  obtain ⟨hu, heq, hdec⟩ := optimal_plane hd p Finset.univ hj hc
  rw [heq] at hdec
  exact ⟨hu, heq, hinc, by simpa using hdec⟩

theorem empty {D : ℕ} (hd : 2 ≤ D) (p : Fin 0 → Fin D → ℤ) :
    let u := solve (points p) (fun i => decide (i ∈ (Finset.univ : Finset (Fin 0))))
    u.1 ≠ 0 ∧ incident p u = Finset.univ ∧ Lens.incidence p = 0 ∧
      decision p false := by
  intro u
  let e : Fin D := ⟨0, by omega⟩
  have hc : Lens.coplanar p Finset.univ := by
    refine ⟨fun j => if j = e then 1 else 0, 0, ?_, fun i _ => Fin.elim0 i⟩
    intro h
    exact one_ne_zero (by simpa only [eq_self, ite_true, Pi.zero_apply] using congrFun h e)
  obtain ⟨hu, heq, hinc, hdec⟩ := univ_optimal hd p hc
  have hb : decide (D + 1 ≤ 0) = false := decide_eq_false (by omega)
  rw [hb] at hdec
  exact ⟨hu, heq, hinc, hdec⟩

theorem line :
    let p : Fin 4 → Fin 3 → ℤ := fun i j => if j = 0 then (i.val : ℤ) else 0
    let u := solve (points p) (fun i => decide (i ∈ (Finset.univ : Finset (Fin 4))))
    Function.Injective p ∧ u.1 ≠ 0 ∧ incident p u = Finset.univ ∧
      Lens.incidence p = 4 ∧ decision p true := by
  intro p u
  have hinj : Function.Injective p := by
    intro i k h
    have h0 : p i 0 = p k 0 := congrFun h 0
    have hv : (i.val : ℤ) = (k.val : ℤ) := by simpa [p] using h0
    exact Fin.ext (by exact_mod_cast hv)
  have hc : Lens.coplanar p Finset.univ := by
    refine ⟨fun j => if j = 1 then 1 else 0, 0, ?_, fun i _ => ?_⟩
    · intro h
      exact one_ne_zero (by simpa only [eq_self, ite_true, Pi.zero_apply] using congrFun h 1)
    · refine Finset.sum_eq_zero fun j _ => ?_
      by_cases hj : j = 1
      · subst j
        have h10 : (1 : Fin 3) ≠ 0 := by decide
        simp [p, h10]
      · simp [hj]
  obtain ⟨hu, heq, hinc, hdec⟩ := univ_optimal (by decide : 2 ≤ 3) p hc
  have hb : decide (3 + 1 ≤ 4) = true := by decide
  rw [hb] at hdec
  exact ⟨hinj, hu, heq, hinc, hdec⟩

end MaxCover.Incidence
