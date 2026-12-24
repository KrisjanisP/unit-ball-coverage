import Lumii.Driver.NormalizeMatching
import Lumii.Driver.VoteAnswer
import MaxCover.RepairSpec

/-! Closed tolerance after a quarter-turn, partner codes and crossed-tie repair. -/

open Lumii.Driver Lumii.Driver.Consensus Lumii.SphereChart
open Lumii.PlaneCut.Ram Lumii.PlaneCut.Ram.Scan Lumii.PlaneCut.Ram.Rewrite

namespace MaxCover.RawMatchingSpec

noncomputable section
open scoped Classical

def e1 : Space := WithLp.toLp 2 ![(1 : ℝ), 0, 0]
def e2 : Space := WithLp.toLp 2 ![(0 : ℝ), 1, 0]
def quarterTurn : Matrix3 := (-e2, e1, WithLp.toLp 2 ![(0 : ℝ), 0, 1])

private lemma turn (x : Space) :
    act quarterTurn x = WithLp.toLp 2 ![-x 1, x 0, x 2] := by
  simp [act, quarterTurn, e1, e2, PiLp.inner_apply, Fin.sum_univ_three]

private lemma turn_isometry : Isometry (act quarterTurn) := by
  apply isometry_iff_dist_eq.mpr
  intro x y
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, dist_eq_norm, dist_eq_norm,
    EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_three, Fin.sum_univ_three, turn, turn]
  simp [PiLp.sub_apply]
  ring

/-- `(7,-2,0)` is optimal at unit scale. Halving it gives a boundary hit;
using it directly as the raw translation loses the sole pair. -/
theorem scaled_boundary :
    let τ : ℝ := 1 / 2
    let p : Fin 1 → Space := fun _ => e1
    let q : Fin 1 → Space := fun _ => (3 : ℝ) • e1
    let y : Space := WithLp.toLp 2 ![(7 : ℝ), -2, 0]
    let J : Finset (Fin 1 × Fin 1) := {(0, 0)}
    let u := fun i => τ⁻¹ • act quarterTurn (p i)
    let v := fun i => τ⁻¹ • q i
    act quarterTurn e1 = e2 ∧
      MatchingAt u v y J ∧ MatchingOpt u v 1 ∧
      RawMatchingAt quarterTurn τ p q (τ • y) J ∧
      ‖act quarterTurn e1 + τ • y - (3 : ℝ) • e1‖ = τ ∧
      τ < ‖act quarterTurn e1 + y - (3 : ℝ) • e1‖ := by
  intro τ p q y J u v
  have hτ : 0 < τ := by norm_num [τ]
  have he : act quarterTurn e1 = e2 := by simp [turn, e1, e2]
  have hit : ‖act quarterTurn e1 + τ • y - (3 : ℝ) • e1‖ = τ := by
    rw [he, ← sq_eq_sq₀ (norm_nonneg _) hτ.le, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    norm_num [e1, e2, τ, y]
  have raw : RawMatchingAt quarterTurn τ p q (τ • y) J := by
    refine ⟨fun _ _ _ _ _ => Subsingleton.elim _ _, fun _ _ _ _ _ => Subsingleton.elim _ _,
      fun _ _ => hit.le⟩
  have unit : MatchingAt u v y J := by
    simpa only [inv_smul_smul₀ hτ.ne'] using
      (raw_matching_iff quarterTurn hτ p q (τ • y) J).mp raw
  refine ⟨he, unit, ⟨⟨y, J, unit, by decide⟩, ?_⟩, raw, hit, ?_⟩
  · intro _ K _
    simpa using K.card_le_univ
  · rw [he, ← sq_lt_sq₀ hτ.le (norm_nonneg _), EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    norm_num [e1, e2, τ, y]

/-- One machine handles both sizes. Every decoded singleton output has
the raw tolerance, the exact count and the one-based partner code. -/
theorem singleton_and_empty :
    let τ : ℝ := 1 / 2
    let input := start (quarterTurn, τ) (fun _ : Fin 1 => (e1, (3 : ℝ) • e1))
    ∃ (M : Machine) (C : ℕ), 0 < C ∧
      (∃ t : Space, RunsOn M input ⟨words (t, (1 : ℝ)), [1], [], []⟩ (C * 2^4) (C * 2)) ∧
      (∀ (t : Space) (k : ℝ) (codes : List ℝ) (T B : ℕ),
        RunsOn M input ⟨words (t, k), codes, [], []⟩ T B →
          ‖act quarterTurn e1 + t - (3 : ℝ) • e1‖ ≤ τ ∧ k = 1 ∧ codes = [1]) ∧
      (∃ t : Space, RunsOn M (start (quarterTurn, τ) (fun _ : Fin 0 => (e1, (3 : ℝ) • e1)))
        ⟨words (t, (0 : ℝ)), [], [], []⟩ C C) := by
  intro τ input
  have hτ : 0 < τ := by norm_num [τ]
  obtain ⟨M, C, hC, machine⟩ := raw_unpaired_machine
  have run := fun n => machine n quarterTurn τ (fun _ => e1) (fun _ => (3 : ℝ) • e1)
    turn_isometry hτ
  obtain ⟨t, J, f, feas, best, code, ht⟩ := run 1
    (fun _ _ h => (h (Subsingleton.elim _ _)).elim)
    (fun _ _ h => (h (Subsingleton.elim _ _)).elim)
  have lower : 1 ≤ J.card := best _ _ scaled_boundary.2.2.2.1
  have size : J.card = 1 := le_antisymm (by simpa using J.card_le_univ) lower
  have mem : (0, 0) ∈ J := by
    rw [J.eq_univ_of_card (by simpa using size)]
    exact Finset.mem_univ _
  have partner : f 0 = 1 := by simpa using ((code 0).2 0).mpr mem
  have out : RunsOn M input ⟨words (t, (1 : ℝ)), [1], [], []⟩ (C * 2^4) (C * 2) := by
    simpa [size, show List.finRange 1 = [0] by decide, partner] using ht
  refine ⟨M, C, hC, ⟨t, out⟩, ?_, ?_⟩
  · intro s k codes T B hs
    obtain ⟨data, labels, _, _⟩ := Quad.mk.inj (hs.deterministic out)
    simp only [words_prod, words_vec, words_real] at data
    have same : s = t := WithLp.ofLp_injective 2
      (List.ofFn_injective (List.append_inj_left data (by simp)))
    subst s
    exact ⟨feas.2.2 _ mem, by simpa using data, labels⟩
  · obtain ⟨s, K, g, _, _, _, hs⟩ := run 0 (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
    exact ⟨s, by simpa [Finset.eq_empty_of_isEmpty K] using hs⟩

/-- The same postblock switches from a missed crossed contact to the last
vote, and returns the origin for an empty tape at any supplied translation. -/
theorem crossed_and_empty :
    let v : Fin 2 → Space := ![0, WithLp.toLp 2 ![(3 : ℝ), 0, 0]]
    let t := target v 1 - source v 0
    ∃ (A : Part) (C : ℕ), covered v t = [] ∧ repair v t = v 1 ∧
      A.Runs (start t v) (finish (repair v t) 1 ([1] : List (Fin 2))) (C * 3) (C * 3) ∧
      ∀ (w : Fin 0 → Space) (s : Space),
        A.Runs (start s w) (finish (0 : Space) 0 ([] : List (Fin 0))) C C := by
  intro v t
  obtain ⟨A, C, post⟩ := repair_answer
  obtain ⟨_, _, _, _, _, miss, labels, _⟩ := RepairSpec.crossed_tie
  have hmiss : covered v t = [] := miss
  have hits : covered v (repair v t) = [1] := labels
  refine ⟨A, C, hmiss, ?_, ?_, ?_⟩
  · simp [repair, hmiss, fallback, show List.finRange 2 = [0, 1] by decide]
  · simpa [hits] using post 2 v t
  · intro w s
    simpa [RepairSpec.empty, covered] using post 0 w s

end
end MaxCover.RawMatchingSpec
