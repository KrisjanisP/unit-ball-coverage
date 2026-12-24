import Lumii.Driver.Repair

/-! Empty votes and an optimal crossed contact missing both votes. -/

open Lumii.Driver Lumii.Driver.Consensus Lumii.SphereChart

namespace MaxCover.RepairSpec

noncomputable section
open scoped Classical

theorem empty (v : Fin 0 → Space) (t : Space) : repair v t = 0 := by
  simp [repair, covered, fallback]

private lemma dist_sq_coords (v w : Space) :
    dist v w ^ 2 = (v 0 - w 0) ^ 2 + (v 1 - w 1) ^ 2 + (v 2 - w 2) ^ 2 := by
  rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  simp only [PiLp.sub_apply]

theorem crossed_tie :
    let v : Fin 2 → Space := ![0, WithLp.toLp 2 ![(3 : ℝ), 0, 0]]
    let t := target v 1 - source v 0
    StrictCloud (source v) ∧ StrictCloud (target v) ∧
      contacts (source v) (target v) t = {(0, 1)} ∧
      MatchingAt (source v) (target v) t (contacts (source v) (target v) t) ∧
      MatchingOpt (source v) (target v) 1 ∧
      covered v t = [] ∧
      covered v (repair v t) = [1] ∧
      ∀ y, (covered v y).length ≤ (covered v (repair v t)).length := by
  intro v t
  obtain ⟨hp, hq⟩ := strict_clouds v (by
    intro i j
    fin_cases i <;> fin_cases j
    · exact ⟨0, by norm_num [v]⟩
    · exact ⟨0, by norm_num [v]⟩
    · exact ⟨0, by norm_num [v]⟩
    · exact ⟨3, by norm_num [v]⟩
    · exact ⟨0, by norm_num [v]⟩
    · exact ⟨0, by norm_num [v]⟩)
  have hit : (0, 1) ∈ contacts (source v) (target v) t := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    change dist t t ≤ 1
    simp
  have diagonal_eq (e : Fin 2 × Fin 2) (he : e ∈ diagonal v t) : e.1 = e.2 := by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he
    rfl
  have hcontacts : contacts (source v) (target v) t = {(0, 1)} := by
    rcases isolated v t with h | ⟨i, j, _, h⟩
    · rw [h] at hit
      exact (by decide : (0 : Fin 2) ≠ 1) (diagonal_eq (0, 1) hit) |>.elim
    · rw [h, Finset.mem_singleton] at hit
      rw [h, ← hit]
  have hmiss : covered v t = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro i hi
    have h := diagonal_subset v t
      (Finset.mem_image.mpr ⟨i, List.mem_toFinset.mpr hi, rfl⟩ :
        (i, i) ∈ diagonal v t)
    rw [hcontacts, Finset.mem_singleton] at h
    exact (by decide : (0 : Fin 2) ≠ 1) ((congrArg Prod.fst h).symm.trans (congrArg Prod.snd h))
  have hdist : dist (v 0) (v 1) = 3 := by
    have hs : dist (v 0) (v 1) ^ 2 = 9 := by
      rw [dist_sq_coords]
      norm_num [v]
    nlinarith only [dist_nonneg (x := v 0) (y := v 1), hs]
  have incompatible (y : Space) (h0 : dist y (v 0) ≤ 1) (h1 : dist y (v 1) ≤ 1) :
      False := by
    linarith only [hdist, dist_triangle_left (v 0) (v 1) y, h0, h1]
  have hRange : List.finRange 2 = [0, 1] := by decide
  have hbound (y : Space) : (covered v y).length ≤ 1 := by
    by_cases h0 : dist y (v 0) ≤ 1 <;> by_cases h1 : dist y (v 1) ≤ 1
    · exact (incompatible y h0 h1).elim
    all_goals simp [covered, hRange, h0, h1]
  have hlast : covered v (v 1) = [1] := by
    have h1 : dist (v 1) (v 1) ≤ 1 := by simp
    have h0 : ¬ dist (v 1) (v 0) ≤ 1 := fun h => incompatible _ h h1
    simp [covered, hRange, h0]
  have hbest (y : Space) : (covered v y).length ≤ (covered v (v 1)).length := by
    simpa [hlast] using hbound y
  have hopt : MatchingOpt (source v) (target v) 1 := by
    have h := contacts_opt hp.2.1 hq.2.1 (t := t) (fun y => by
      simpa [hcontacts, hlast] using contact_bound v (v 1) hbest y)
    simpa [hcontacts] using h
  have hrepair : repair v t = v 1 := by
    simp [repair, hmiss, fallback, hRange]
  exact ⟨hp, hq, hcontacts, contacts_matching hp.2.1 hq.2.1 t, hopt, hmiss,
    hrepair ▸ hlast, fun y => hrepair ▸ hbest y⟩

end
end MaxCover.RepairSpec
