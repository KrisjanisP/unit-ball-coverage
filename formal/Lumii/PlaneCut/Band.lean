import Lumii.PlaneCut.Edges

/-! Continuous graph bands, including the case of collapsed end fibres. -/

open Set Lumii.SphereChart

namespace Lumii.PlaneCut
noncomputable section

structure Band where
  lo : ℝ
  hi : ℝ
  proper : lo < hi
  lower : ℝ → ℝ
  upper : ℝ → ℝ
  lower_cont : Continuous lower
  upper_cont : Continuous upper
  gap : ∀ t ∈ Ioo lo hi, lower t < upper t

def Band.region (b : Band) : Set Plane :=
  {x | b.lo < x 0 ∧ x 0 < b.hi ∧ b.lower (x 0) < x 1 ∧ x 1 < b.upper (x 0)}

def Band.closed (b : Band) : Set Plane :=
  {x | b.lo ≤ x 0 ∧ x 0 ≤ b.hi ∧ b.lower (x 0) ≤ x 1 ∧ x 1 ≤ b.upper (x 0)}

def Band.probe (b : Band) : Plane :=
  point ((b.lo + b.hi) / 2)
    ((b.lower ((b.lo + b.hi) / 2) + b.upper ((b.lo + b.hi) / 2)) / 2)

theorem Band.isOpen (b : Band) : IsOpen b.region := by
  unfold Band.region
  have h0 : Continuous (fun x : Plane => x 0) := by fun_prop
  have h1 : Continuous (fun x : Plane => x 1) := by fun_prop
  exact (isOpen_lt continuous_const h0).inter ((isOpen_lt h0 continuous_const).inter
    ((isOpen_lt (b.lower_cont.comp h0) h1).inter
    (isOpen_lt h1 (b.upper_cont.comp h0))))

theorem Band.probe_mem (b : Band) : b.probe ∈ b.region := by
  have ht : (b.lo + b.hi) / 2 ∈ Ioo b.lo b.hi := by
    constructor <;> linarith [b.proper]
  have hg := b.gap _ ht
  simp only [Band.probe, Band.region, mem_ofPred_eq, point,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  exact ⟨ht.1, ht.2, by linarith, by linarith⟩

theorem Band.gap_closed (b : Band) {t : ℝ} (ht : t ∈ Icc b.lo b.hi) :
    b.lower t ≤ b.upper t := by
  have hc : IsClosed {t | b.lower t ≤ b.upper t} :=
    isClosed_le b.lower_cont b.upper_cont
  have hs : Ioo b.lo b.hi ⊆ {t | b.lower t ≤ b.upper t} := by
    intro x hx
    exact le_of_lt (b.gap x hx)
  have hcl : closure (Ioo b.lo b.hi) = Icc b.lo b.hi :=
    closure_Ioo (ne_of_lt b.proper)
  exact hc.closure_subset_iff.mpr hs (hcl.symm ▸ ht)

def Band.param (b : Band) (p : ℝ × ℝ) : Plane :=
  point p.1 ((1 - p.2) * b.lower p.1 + p.2 * b.upper p.1)

theorem Band.param_cont (b : Band) : Continuous b.param := by
  unfold Band.param point
  have hl : Continuous (fun p : ℝ × ℝ => b.lower p.1) :=
    b.lower_cont.comp continuous_fst
  have hu : Continuous (fun p : ℝ × ℝ => b.upper p.1) :=
    b.upper_cont.comp continuous_fst
  fun_prop

theorem Band.region_image (b : Band) :
    b.param '' (Ioo b.lo b.hi ×ˢ Ioo (0 : ℝ) 1) = b.region := by
  ext x
  constructor
  · rintro ⟨⟨t, s⟩, ⟨ht, hs⟩, rfl⟩
    have hg := b.gap t ht
    have hp := mul_pos hs.1 (sub_pos.mpr hg)
    have hq := mul_pos (sub_pos.mpr hs.2) (sub_pos.mpr hg)
    simp only [Band.param, Band.region, mem_ofPred_eq, point,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    refine ⟨ht.1, ht.2, ?_, ?_⟩ <;> nlinarith
  · intro hx
    have hx' : b.lo < x 0 ∧ x 0 < b.hi ∧ b.lower (x 0) < x 1 ∧
        x 1 < b.upper (x 0) := hx
    let s := (x 1 - b.lower (x 0)) / (b.upper (x 0) - b.lower (x 0))
    have hd : 0 < b.upper (x 0) - b.lower (x 0) := by linarith [hx'.2.2.1, hx'.2.2.2]
    have hs0 : 0 < s := div_pos (by linarith [hx'.2.2.1]) hd
    have hs1 : s < 1 := (div_lt_one hd).2 (by linarith [hx'.2.2.2])
    refine ⟨(x 0, s), ⟨⟨hx'.1, hx'.2.1⟩, ⟨hs0, hs1⟩⟩, ?_⟩
    have he : (1 - s) * b.lower (x 0) + s * b.upper (x 0) = x 1 := by
      dsimp [s]
      field_simp
      ring
    ext i
    fin_cases i <;> simp [Band.param, point, he]

theorem Band.preconnected (b : Band) : IsPreconnected b.region := by
  rw [← b.region_image]
  exact (isPreconnected_Ioo.prod isPreconnected_Ioo).image _ b.param_cont.continuousOn

theorem Band.closed_image (b : Band) :
    b.param '' (Icc b.lo b.hi ×ˢ Icc (0 : ℝ) 1) = b.closed := by
  ext x
  constructor
  · rintro ⟨⟨t, s⟩, ⟨ht, hs⟩, rfl⟩
    have hg := b.gap_closed ht
    have hp := mul_nonneg hs.1 (sub_nonneg.mpr hg)
    have hq := mul_nonneg (sub_nonneg.mpr hs.2) (sub_nonneg.mpr hg)
    simp only [Band.param, Band.closed, mem_ofPred_eq, point,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨ht.1, ht.2, by nlinarith, by nlinarith⟩
  · intro hx
    have hx' : b.lo ≤ x 0 ∧ x 0 ≤ b.hi ∧ b.lower (x 0) ≤ x 1 ∧
        x 1 ≤ b.upper (x 0) := hx
    by_cases hd : b.lower (x 0) = b.upper (x 0)
    · refine ⟨(x 0, 0), ⟨⟨hx'.1, hx'.2.1⟩, by norm_num⟩, ?_⟩
      have he : b.lower (x 0) = x 1 := by linarith [hx'.2.2.1, hx'.2.2.2]
      ext i
      fin_cases i <;> simp [Band.param, point, he]
    · let s := (x 1 - b.lower (x 0)) / (b.upper (x 0) - b.lower (x 0))
      have hp : 0 < b.upper (x 0) - b.lower (x 0) := by
        have := b.gap_closed (show x 0 ∈ Icc b.lo b.hi from ⟨hx'.1, hx'.2.1⟩)
        exact sub_pos.mpr (lt_of_le_of_ne this hd)
      have hs0 : 0 ≤ s := div_nonneg (by linarith [hx'.2.2.1]) (le_of_lt hp)
      have hs1 : s ≤ 1 := (div_le_one hp).2 (by linarith [hx'.2.2.2])
      refine ⟨(x 0, s), ⟨⟨hx'.1, hx'.2.1⟩, ⟨hs0, hs1⟩⟩, ?_⟩
      have he : (1 - s) * b.lower (x 0) + s * b.upper (x 0) = x 1 := by
        dsimp [s]
        field_simp
        ring
      ext i
      fin_cases i <;> simp [Band.param, point, he]

theorem Band.compact (b : Band) : IsCompact b.closed := by
  rw [← b.closed_image]
  exact (isCompact_Icc.prod isCompact_Icc).image b.param_cont

theorem Band.closure_eq (b : Band) : closure b.region = b.closed := by
  apply subset_antisymm
  · apply closure_minimal _ b.compact.isClosed
    intro x hx
    exact ⟨le_of_lt hx.1, le_of_lt hx.2.1, le_of_lt hx.2.2.1,
      le_of_lt hx.2.2.2⟩
  · rw [← b.closed_image, ← b.region_image]
    apply subset_trans ?_ (image_closure_subset_closure_image b.param_cont)
    rw [closure_prod_eq, closure_Ioo (ne_of_lt b.proper),
      closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]

end
end Lumii.PlaneCut
