import Lumii.ScoreBound.Approximation

/-! Count matches on `r` prescribed coordinates by fixing the coordinates
first and then choosing the remaining entries of the demand. -/

namespace Lumii.ScoreBound

theorem assignments_card {D m : ℕ} (c : Choice D m) (R : Finset (Fin D)) :
    (Finset.univ.filter (fun b : Choice D m => ∀ j ∈ R, b j = c j)).card ≤ m^(D - R.card) := by
  classical
  let f : Choice D m → (↥(Rᶜ : Finset (Fin D)) → Fin m) := fun b j => b j.1
  calc
    _ ≤ (Finset.univ : Finset (↥(Rᶜ : Finset (Fin D)) → Fin m)).card := by
      refine Finset.card_le_card_of_injOn f (fun _ _ => Finset.mem_univ _) ?_
      intro a ha b hb hab
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      funext j
      by_cases hj : j ∈ R
      · exact (ha j hj).trans (hb j hj).symm
      · exact congrFun hab ⟨j, Finset.mem_compl.mpr hj⟩
    _ = m ^ (D - R.card) := by
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_coe, Finset.card_compl,
        Fintype.card_fin m, Fintype.card_fin D]

theorem agreement_moment {D m r : ℕ} (A : Finset (Choice D m)) (c : Choice D m) :
    (∑ b ∈ A, (agreements b c).choose r) ≤ D.choose r * m ^ (D - r) := by
  let U : Finset (Finset (Fin D)) := (Finset.univ : Finset (Fin D)).powersetCard r
  have hchoose (b : Choice D m) :
      (agreements b c).choose r = ∑ R ∈ U, if ∀ j ∈ R, b j = c j then 1 else 0 := by
    rw [agreements, ← Finset.card_powersetCard]
    refine Eq.trans (b := (U.filter fun R => ∀ j ∈ R, b j = c j).card) ?_ ?_
    · apply congrArg Finset.card
      ext R
      simp only [U, Finset.mem_powersetCard, Finset.mem_filter]
      constructor
      · rintro ⟨hsub, hcard⟩
        exact ⟨⟨Finset.subset_univ R, hcard⟩, fun j hj => (Finset.mem_filter.mp (hsub hj)).2⟩
      · rintro ⟨⟨_, hcard⟩, hagree⟩
        exact ⟨fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ j, hagree j hj⟩, hcard⟩
    · rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  calc
    (∑ b ∈ A, (agreements b c).choose r)
      = ∑ b ∈ A, ∑ R ∈ U, if ∀ j ∈ R, b j = c j then 1 else 0 :=
        Finset.sum_congr rfl fun b _ => hchoose b
    _ = ∑ R ∈ U, ∑ b ∈ A, if ∀ j ∈ R, b j = c j then 1 else 0 :=
        Finset.sum_comm
    _ ≤ ∑ _R ∈ U, m ^ (D - r) := by
        refine Finset.sum_le_sum fun R hR => ?_
        simp only [U, Finset.mem_powersetCard] at hR
        rw [← Finset.sum_filter (fun b : Choice D m => ∀ j ∈ R, b j = c j) (fun _ => (1 : ℕ)),
          ← Finset.card_eq_sum_ones, ← hR.2]
        refine le_trans ?_ (assignments_card c R)
        exact Finset.card_le_card fun b hb =>
          Finset.mem_filter.mpr ⟨Finset.mem_univ b, (Finset.mem_filter.mp hb).2⟩
    _ = D.choose r * m ^ (D - r) := by
        rw [Finset.sum_const, Nat.nsmul_eq_mul]
        dsimp only [U]
        rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

end Lumii.ScoreBound
