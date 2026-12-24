import Lumii.Driver.Certificate

/-! Three optimal pairs and a negative decision. The machine may return
any of the three lines through the pairs. -/

open Lumii Lumii.Reduction Lumii.Lens.Elimination
open Lumii.PlaneCut.Ram.Scan Lumii.PlaneCut.Ram.Rewrite

namespace MaxCover.Triangle

def p : Fin 3 → Fin 2 → ℤ := ![![0,0],![1,0],![0,1]]

private lemma p_inj : Function.Injective p := by
  intro i j h
  fin_cases i <;> fin_cases j <;>
    first
    | rfl
    | exact absurd (congrFun h 0) (by decide)
    | exact absurd (congrFun h 1) (by decide)

private lemma no_triple {J : Finset (Fin 3)} (hJ : Lens.coplanar p J) : J.card ≠ 3 := by
  intro hc
  have huniv : J = Finset.univ := Finset.eq_univ_of_card J (by simpa using hc)
  subst huniv
  obtain ⟨b, γ, hb, hmem⟩ := hJ
  have h0 := hmem 0 (Finset.mem_univ 0)
  have h1 := hmem 1 (Finset.mem_univ 1)
  have h2 := hmem 2 (Finset.mem_univ 2)
  rw [Fin.sum_univ_two] at h0 h1 h2
  simp only [p, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2
  norm_num at h0 h1 h2
  apply hb
  funext j
  fin_cases j
  · change b 0 = 0; linarith
  · change b 1 = 0; linarith

theorem triangle_spec :
    Function.Injective p ∧
    Lens.incidence p = 2 ∧
    (∀ i j : Fin 3, i ≠ j →
      Lens.coplanar p ({i, j} : Finset (Fin 3)) ∧
      ({i, j} : Finset (Fin 3)).card = Lens.incidence p) ∧
    Driver.decision p false := by
  obtain ⟨⟨I, hI, hIcard⟩, hmax⟩ := Lens.incidence_spec (D := 2) le_rfl p
  have hle : Lens.incidence p ≤ 2 := by
    have h3 : I.card ≤ 3 := by simpa using Finset.card_le_univ I
    have hne : I.card ≠ 3 := no_triple hI
    rw [← hIcard]
    omega
  have hge : 2 ≤ Lens.incidence p := by
    have h01 := hmax ({0, 1} : Finset (Fin 3)) (Lens.pair_hyperplane le_rfl p 0 1)
    rw [Finset.card_pair (by decide : (0 : Fin 3) ≠ 1)] at h01
    exact h01
  have hinc : Lens.incidence p = 2 := by omega
  refine ⟨p_inj, hinc, ?_, ?_⟩
  · intro i j hij
    exact ⟨Lens.pair_hyperplane le_rfl p i j, by rw [Finset.card_pair hij, hinc]⟩
  · rw [Driver.decision]
    constructor
    · intro h
      cases h
    · rintro ⟨J, hJ, hc⟩
      exact absurd hc (no_triple hJ)

theorem triangle_run {M : Machine} {T S : ℕ → ℕ} (h : Driver.HyperplaneSolver 2 M T S) :
    ∃ u : Equation 2, u.1 ≠ 0 ∧ (Driver.incident p u).card = 2 ∧
      Driver.RunsOn M (Driver.start () (Driver.points p))
        (Driver.certificate u (Driver.incident p u) false) (T 3) (S 3) := by
  obtain ⟨hinj, hinc, _, hfalse⟩ := triangle_spec
  obtain ⟨u, b, hu, hcard, hdec, hrun⟩ := h 3 p hinj
  cases b with
  | true => exact absurd (hfalse.mpr (hdec.mp rfl)) (by decide)
  | false => exact ⟨u, hu, hcard.trans hinc, hrun⟩

end MaxCover.Triangle
