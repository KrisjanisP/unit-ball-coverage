import Lumii.PlaneCut.Wall.Gap
import Lumii.PlaneCut.Wall.SideContacts

/-! Incidences at extrema, clipping points and interior contacts.
A boundary contact is charged to a parent side, never to an interior pair. -/

namespace Lumii.PlaneCut.Wall
noncomputable section
open scoped Classical
open Set Lumii.SphereChart Lumii.PlanarCandidates

private def tipMarks (k : Key) : Finset (Side × ℝ) :=
  ((Finset.univ : Finset Bool) ×ˢ {k.1 0 + Real.sqrt k.2, k.1 0 - Real.sqrt k.2}).image
    (fun p => (Side.arc k p.1, p.2))

private def contactMark (k : Key) (p : Plane) : Side × ℝ :=
  (Side.arc k (decide (k.1 1 < p 1)), p 0)

/-- Candidate columns where a sampled branch ends or meets another bound. -/
private def rawMarks (c : Trapezoid) (H : Finset Key) : Finset (Side × ℝ) :=
  (H.biUnion fun k => tipMarks k ∪
    ((sidePoints k c.bottom).image (contactMark k) ∪
      (sidePoints k c.top).image (contactMark k))) ∪
  (((H ×ˢ H).filter (fun p => finiteMeet c.band.region p.1 p.2)).biUnion fun p =>
    (pairPoints p.1 p.2).image (contactMark p.1))

/-- Reject spurious roots, including contacts with the wrong semicircle
and horizontal-line candidates produced by a negative radicand. -/
def marks (c : Trapezoid) (H : Finset Key) : Finset (Side × ℝ) :=
  (rawMarks c H).filter fun z =>
    rad z.1 z.2 = 0 ∨ (0 < rad z.1 z.2 ∧ ∃ t ∈ tokens c H, 0 ≤ rad t z.2 ∧
      z.1 ≠ t ∧ z.1.height z.2 = t.height z.2)

theorem marks_card (c : Trapezoid) (H : Finset Key) :
    (marks c H).card ≤ 8 * H.card + 2 * (pairs H c.band.region).card := by
  have htip (k : Key) : (tipMarks k).card ≤ 4 := by
    have hcols : ({k.1 0 + Real.sqrt k.2, k.1 0 - Real.sqrt k.2} : Finset ℝ).card ≤ 2 :=
      (Finset.card_insert_le _ _).trans (by simp)
    unfold tipMarks
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_product, Finset.card_univ, Fintype.card_bool]
    exact Nat.mul_le_mul_left 2 hcols
  have hside (k : Key) (s : Side) : ((sidePoints k s).image (contactMark k)).card ≤ 2 :=
    Finset.card_image_le.trans (sidePoints_card k s)
  have hpair : (H ×ˢ H).filter (fun p => finiteMeet c.band.region p.1 p.2) =
      pairs H c.band.region := by
    ext p
    simp [pairs, finiteMeet_eq, meet]
  apply (Finset.card_filter_le _ _).trans
  unfold rawMarks
  rw [hpair]
  apply (Finset.card_union_le _ _).trans
  apply Nat.add_le_add
  · rw [Nat.mul_comm 8]
    apply Finset.card_biUnion_le_card_mul
    intro k _
    change _ ≤ 4 + 4
    refine (Finset.card_union_le _ _).trans (Nat.add_le_add (htip k) ?_)
    exact (Finset.card_union_le _ _).trans
      (Nat.add_le_add (hside k c.bottom) (hside k c.top))
  · rw [Nat.mul_comm 2]
    exact Finset.card_biUnion_le_card_mul _ _ _ fun p _ =>
      Finset.card_image_le.trans (card_pairPoints_le p.1 p.2)

theorem mark_zero {c : Trapezoid} {H : Finset Key} {k : Key} {u : Bool} {x : ℝ}
    (hk : k ∈ H) (hr : rad (.arc k u) x = 0) : (Side.arc k u, x) ∈ marks c H := by
  change k.2 - (x - k.1 0)^2 = 0 at hr
  have he : k.2 = (x - k.1 0)^2 := sub_eq_zero.mp hr
  have hsq : (x - k.1 0)^2 = (Real.sqrt k.2)^2 :=
    he.symm.trans (Real.sq_sqrt (he ▸ sq_nonneg (x - k.1 0))).symm
  have hx : x = k.1 0 + Real.sqrt k.2 ∨ x = k.1 0 - Real.sqrt k.2 := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  refine Finset.mem_filter.mpr ⟨?_,Or.inl hr⟩
  refine Finset.mem_union.mpr (Or.inl (Finset.mem_biUnion.mpr
    ⟨k, hk, Finset.mem_union.mpr (Or.inl ?_)⟩))
  apply Finset.mem_image.mpr
  refine ⟨(u, x), Finset.mem_product.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
  simpa only [Finset.mem_insert, Finset.mem_singleton] using hx

private theorem contactMark_arc {k : Key} {u : Bool} {x : ℝ}
    (hr : 0 < rad (.arc k u) x) : contactMark k (arcPath k u x) = (Side.arc k u, x) := by
  have hs : 0 < Real.sqrt (k.2 - (x - k.1 0)^2) := Real.sqrt_pos.2 hr
  have hu : decide (k.1 1 < arcPath k u x 1) = u := by
    cases u with
    | false =>
      apply decide_eq_false
      simp [arcPath, point]
    | true =>
      apply decide_eq_true
      simpa [arcPath, point] using hs
  unfold contactMark
  rw [hu]
  simp [arcPath, point]

private theorem arcRad_nonneg {s : Side} {x : ℝ} (h : 0 ≤ rad s x) :
    ∀ l v, s = Side.arc l v → 0 ≤ l.2 - (x - l.1 0)^2 := by
  rintro l v rfl
  exact h

theorem mark_tie {c : Trapezoid} {H : Finset Key} {k : Key} {u : Bool} {x : ℝ}
    {s : Side} (hk : k ∈ H) (hr : 0 < rad (.arc k u) x)
    (hx : x ∈ Ioo c.band.lo c.band.hi) (hl : c.band.lower x ≤ (Side.arc k u).height x)
    (hu : (Side.arc k u).height x ≤ c.band.upper x) (hn : Side.arc k u ≠ c.bottom)
    (ht : Side.arc k u ≠ c.top) (hs : s ∈ tokens c H) (hdef : 0 ≤ rad s x)
    (hne : Side.arc k u ≠ s) (he : (Side.arc k u).height x = s.height x) :
    (Side.arc k u, x) ∈ marks c H := by
  refine Finset.mem_filter.mpr ⟨?_,Or.inr ⟨hr,s,hs,hdef,hne,he⟩⟩
  have contact {t : Side} (hnt : Side.arc k u ≠ t) (hdt : 0 ≤ rad t x)
      (het : (Side.arc k u).height x = t.height x) :
      arcPath k u x ∈ sidePoints k t :=
    sidePoints_mem k u x t hr hnt (arcRad_nonneg hdt) het
  have boundary {t : Side} (hnt : Side.arc k u ≠ t) (hdt : t.defined c.band)
      (het : (Side.arc k u).height x = t.height x) :
      (Side.arc k u, x) ∈ (sidePoints k t).image (contactMark k) :=
    Finset.mem_image.mpr ⟨arcPath k u x, contact hnt (rad_pos hdt hx).le het,
      contactMark_arc hr⟩
  rcases hl.eq_or_lt with hl | hl
  · rw [c.lower] at hl
    exact Finset.mem_union.mpr (Or.inl (Finset.mem_biUnion.mpr ⟨k, hk,
      Finset.mem_union.mpr (Or.inr (Finset.mem_union.mpr
        (Or.inl (boundary hn c.bottom_defined hl.symm))))⟩))
  rcases hu.eq_or_lt with hu | hu
  · rw [c.upper] at hu
    exact Finset.mem_union.mpr (Or.inl (Finset.mem_biUnion.mpr ⟨k, hk,
      Finset.mem_union.mpr (Or.inr (Finset.mem_union.mpr
        (Or.inr (boundary ht c.top_defined hu))))⟩))
  rcases mem_tokens.mp hs with rfl | rfl | ⟨l, hlH, v, rfl⟩
  · rw [c.lower, he] at hl
    exact (lt_irrefl _ hl).elim
  · rw [c.upper, he] at hu
    exact (lt_irrefl _ hu).elim
  have hkl : k ≠ l := by
    intro h
    subst l
    exact hne (congrArg (Side.arc k) (arc_injective hr he))
  have hp : arcPath k u x ∈ pairPoints k l := contact hne hdef he
  have hpx : arcPath k u x 0 = x := by simp [arcPath, point]
  have hregion : arcPath k u x ∈ c.band.region := by
    change c.band.lo < arcPath k u x 0 ∧ arcPath k u x 0 < c.band.hi ∧
      c.band.lower (arcPath k u x 0) < (Side.arc k u).height x ∧
      (Side.arc k u).height x < c.band.upper (arcPath k u x 0)
    rw [hpx]
    exact ⟨hx.1, hx.2, hl, hu⟩
  apply Finset.mem_union.mpr
  right
  refine Finset.mem_biUnion.mpr ⟨(k, l), Finset.mem_filter.mpr
    ⟨Finset.mem_product.mpr ⟨hk, hlH⟩, hkl, arcPath k u x, hp, hregion⟩, ?_⟩
  exact Finset.mem_image.mpr ⟨arcPath k u x, hp, contactMark_arc hr⟩

end
end Lumii.PlaneCut.Wall
