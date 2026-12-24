import Lumii.Driver.DoubleTest

/-! In the four-point example, any winning disk covers seven of the
eight encoded sites and doubles the same three source labels. -/

open Lumii

namespace MaxCover.FourPoints

def p : Fin 4 → Fin 2 → ℤ := ![![0, 0], ![1, 0], ![2, 0], ![0, 1]]

private theorem p_inj : Function.Injective p := by
  have h : ∀ i j : Fin 4, p i = p j → i = j := by decide
  exact fun _ _ => h _ _

theorem incidence :
    Lens.incidence p = 3 ∧
      ∀ J : Finset (Fin 4), Lens.coplanar p J → J.card = 3 → J = {0, 1, 2} := by
  have hp : p 0 0 = 0 ∧ p 0 1 = 0 ∧ p 1 0 = 1 ∧ p 1 1 = 0 ∧
      p 2 0 = 2 ∧ p 2 1 = 0 ∧ p 3 0 = 0 ∧ p 3 1 = 1 := by decide
  have h012 : Lens.coplanar p ({0, 1, 2} : Finset (Fin 4)) := by
    refine ⟨fun j => (j.val : ℝ), 0, ?_, fun i hi => ?_⟩
    · intro h
      have h1 := congrFun h 1
      norm_num at h1
    · rw [Fin.sum_univ_two]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl <;> norm_num [hp]
  have hsub : ∀ J : Finset (Fin 4), Lens.coplanar p J → 3 ≤ J.card → J = {0, 1, 2} := by
    intro J hJ hcard
    by_cases h3 : (3 : Fin 4) ∈ J
    · exfalso
      have hcard' : 1 < (J.erase 3).card := by
        rw [Finset.card_erase_of_mem h3]
        omega
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hcard'
      obtain ⟨w, γ, hw, hplane⟩ := hJ
      have ha3 : a ≠ 3 := (Finset.mem_erase.mp ha).1
      have hb3 : b ≠ 3 := (Finset.mem_erase.mp hb).1
      have eha := hplane a (Finset.mem_erase.mp ha).2
      have ehb := hplane b (Finset.mem_erase.mp hb).2
      have eh3 := hplane 3 h3
      rw [Fin.sum_univ_two] at eha ehb eh3
      have hw0 : w 0 = 0 ∧ w 1 = 0 := by
        fin_cases a <;> fin_cases b <;>
          first
          | exact absurd rfl hab
          | exact absurd rfl ha3
          | exact absurd rfl hb3
          | (norm_num [hp] at eha ehb eh3; constructor <;> linarith)
      apply hw
      funext j
      fin_cases j <;> simp [hw0]
    · have hsub012 : J ⊆ ({0, 1, 2} : Finset (Fin 4)) := by
        intro i hi
        fin_cases i <;> first | exact absurd hi h3 | decide
      have hcard012 : ({0, 1, 2} : Finset (Fin 4)).card ≤ J.card := by
        rwa [show ({0, 1, 2} : Finset (Fin 4)).card = 3 by decide]
      exact Finset.eq_of_subset_of_card_le hsub012 hcard012
  obtain ⟨⟨I, hI, hIcard⟩, hmax⟩ := Lens.incidence_spec (D := 2) (by decide) p
  have hle : 3 ≤ Lens.incidence p := by
    have h := hmax {0, 1, 2} h012
    rwa [show ({0, 1, 2} : Finset (Fin 4)).card = 3 by decide] at h
  have hIeq : I = {0, 1, 2} := hsub I hI (hIcard.symm ▸ hle)
  have hinc : Lens.incidence p = 3 := by
    rw [← hIcard, hIeq]
    decide
  exact ⟨hinc, fun J hJ hcard => hsub J hJ hcard.ge⟩

theorem seven :
    let q := Driver.encoded (D := 2) (by decide) p
    (∃ x, (Driver.covered q x).length = 7) ∧
      (∀ x, (Driver.covered q x).length ≤ 7) ∧
      (∀ x, (Driver.covered q x).length = 7 →
        Lens.doubles (Lens.targets (by decide) (Lens.height p) p) x = {0, 1, 2}) := by
  intro q
  obtain ⟨_, _, _, hred⟩ := Driver.linear_reduction (D := 2) (by decide)
  obtain ⟨_, _, _, hex, hle, _⟩ := hred 4 p p_inj
  have hinc : Lens.incidence p = 3 := incidence.1
  rw [hinc] at hex hle
  refine ⟨hex, hle, fun x hx => ?_⟩
  obtain ⟨hcard, hcop⟩ :=
    Driver.double_spec (by decide) p p_inj x (fun z => (hle z).trans_eq hx.symm)
  rw [hinc] at hcard
  exact incidence.2 _ hcop hcard

end MaxCover.FourPoints
