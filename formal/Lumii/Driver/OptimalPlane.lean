import Lumii.Lens.Elimination
import Lumii.Driver.Certificate

/-! A nonzero equation through a maximum coplanar subset has exactly
that subset as its equality set, including when the input is empty. -/

open Lumii.Reduction Lumii.Lens.Elimination

namespace Lumii.Driver

theorem optimal_plane {D n : ℕ} (hd : 2 ≤ D) (p : Fin n → Fin D → ℤ)
    (J : Finset (Fin n)) (hj : J.card = Lens.incidence p) (hc : Lens.coplanar p J) :
    let u := solve (points p) (fun i => decide (i ∈ J))
    u.1 ≠ 0 ∧ incident p u = J ∧ decision p (decide (D+1 ≤ (incident p u).card)) := by
  intro u
  have hres (v : Equation D) (i : Fin n) :
      Lens.Elimination.residual (points p i) v = 0 ↔ ∑ j, v.1 j * (p i j : ℝ) = v.2 := by
    simp only [Lens.Elimination.residual, sub_eq_zero, points, Lens.vec, PiLp.inner_apply,
      Real.inner_apply]
  obtain ⟨b, γ, hb, hJ⟩ := hc
  obtain ⟨hu_ne, hu_res⟩ :
      u.1 ≠ 0 ∧ ∀ i, decide (i ∈ J) = true → Lens.Elimination.residual (points p i) u = 0 :=
    solve_spec (points p) (fun i => decide (i ∈ J))
      ⟨(WithLp.toLp 2 b, γ), fun h => hb ((WithLp.toLp_eq_zero 2).mp h),
        fun i hi => (hres (WithLp.toLp 2 b, γ) i).mpr (hJ i (of_decide_eq_true hi))⟩
  have hsub : J ⊆ incident p u := by
    intro i hi
    rw [incident, Finset.mem_filter]
    exact ⟨Finset.mem_univ i, (hres u i).mp (hu_res i (decide_eq_true hi))⟩
  have hcop : Lens.coplanar p (incident p u) :=
    ⟨u.1.ofLp, u.2, fun h => hu_ne ((WithLp.ofLp_eq_zero 2).mp h), fun i hi => by
      rw [incident, Finset.mem_filter] at hi
      exact hi.2⟩
  have hmax := (Lens.incidence_spec hd p).2
  have heq : incident p u = J :=
    (Finset.eq_of_subset_of_card_le hsub ((hmax (incident p u) hcop).trans_eq hj.symm)).symm
  refine ⟨hu_ne, heq, ?_⟩
  rw [decision, decide_eq_true_eq, heq]
  constructor
  · intro hle
    obtain ⟨I, hIsub, hIcard⟩ := Finset.exists_subset_card_eq hle
    exact ⟨I, ⟨b, γ, hb, fun i hi => hJ i (hIsub hi)⟩, hIcard⟩
  · rintro ⟨I, hIcop, hIcard⟩
    rw [← hIcard, hj]
    exact hmax I hIcop

end Lumii.Driver
