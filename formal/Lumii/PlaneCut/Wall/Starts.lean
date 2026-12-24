import Lumii.PlaneCut.Wall.Fibre

/-!
Count children by left endpoints of runs, not by the number of temporary
slabs. A mark can pay once as a lower boundary, once as an upper boundary
and once for an intervening height. Uniqueness is tested just to the right,
so no generic-position assumption is needed on the column itself.
-/

open Set Filter Topology

namespace Lumii.PlaneCut.Wall
noncomputable section
open scoped Classical

variable {c : Trapezoid} {H : Finset Key} {g f : Gap} {z w : Strip Gap} {x r : ℝ}

theorem face_spec (hz : z ∈ faces c H) :
    z.2.1 < z.2.2 ∧ z.2.1 ∉ domain c H z.1 ∧ z.2.2 ∉ domain c H z.1 ∧
      Ioo z.2.1 z.2.2 ⊆ domain c H z.1 :=
  strip_spec (domain_open c H) (frontier_column c H) hz

theorem face_closed (hz : z ∈ faces c H) (hx : x ∈ Icc z.2.1 z.2.2) : Limit c H z.1 x :=
  gap_limit (strip_closed (domain_open c H) (frontier_column c H) hz hx)

theorem opens_right (hz : z ∈ faces c H) (he : z.2.1 = x) :
    ∀ᶠ y in 𝓝[>] x, Good c H z.1 y := by
  rw [← he]
  obtain ⟨hl,_,_,hu⟩ := face_spec hz
  exact Filter.mem_of_superset (Ioo_mem_nhdsGT hl) hu

private theorem cross (hx : x ∈ Ioo c.band.lo c.band.hi)
    (h : intervenes c g x r) (j : intervenes c f x r) :
    ∀ᶠ y in 𝓝[>] x, g.1.height y < f.2.height y := by
  have lt : g.1.height x < f.2.height x := by
    rcases h.1 with h | ⟨e,h⟩ <;> rcases j.2 with j | ⟨d,j⟩
    · exact h.trans j
    · exact h.trans_eq j
    · exact h.trans_lt j
    · rw [e,d]; exact sides_lt hx
  exact mem_nhdsWithin_of_mem_nhds ((isOpen_lt (height_cont _) (height_cont _)).mem_nhds lt)

private abbrev Mark := Side × ℝ
private abbrev Ticket := Side ⊕ Mark ⊕ Mark ⊕ Mark

private def pay (c : Trapezoid) (z : Strip Gap) : Ticket → Prop
  | .inl s => z.2.1 = c.band.lo ∧ z.1.1 = s
  | .inr (.inl m) => z.2.1 = m.2 ∧ z.1.1 = m.1
  | .inr (.inr (.inl m)) => z.2.1 = m.2 ∧ z.1.2 = m.1
  | .inr (.inr (.inr m)) => z.2.1 = m.2 ∧ m.2 ∈ Ioo c.band.lo c.band.hi ∧
      intervenes c z.1 m.2 (m.1.height m.2)

private theorem pay_exists (hz : z ∈ faces c H) :
    let M := marks c H
    ∃ t ∈ (tokens c H).disjSum (M.disjSum (M.disjSum M)), pay c z t := by
  have h := face_spec hz
  have l := face_closed hz (left_mem_Icc.mpr h.1.le)
  rcases l.within.1.eq_or_lt with he | lt
  · exact ⟨.inl z.1.1, Finset.inl_mem_disjSum.mpr l.left, he.symm, rfl⟩
  obtain ⟨y,hy⟩ := exists_between h.1
  have j : Good c H z.1 y := h.2.2.2 hy
  have hx : z.2.1 ∈ Ioo c.band.lo c.band.hi := ⟨lt,hy.1.trans j.within.2⟩
  rcases l.stop hx h.2.1 with hm | hm | ⟨s,hm,hu⟩
  · exact ⟨.inr (.inl _), Finset.inr_mem_disjSum.mpr (Finset.inl_mem_disjSum.mpr hm), rfl, rfl⟩
  · exact ⟨.inr (.inr (.inl _)), Finset.inr_mem_disjSum.mpr
      (Finset.inr_mem_disjSum.mpr (Finset.inl_mem_disjSum.mpr hm)), rfl, rfl⟩
  · exact ⟨.inr (.inr (.inr _)), Finset.inr_mem_disjSum.mpr
      (Finset.inr_mem_disjSum.mpr (Finset.inr_mem_disjSum.mpr hm)), rfl, hx, hu⟩

private theorem same_start (hz : z ∈ faces c H) (hw : w ∈ faces c H)
    (a : z.2.1 = x) (b : w.2.1 = x) (s : z.1.1 = w.1.1 ∨ z.1.2 = w.1.2) : z = w := by
  obtain ⟨y,h,j⟩ := ((opens_right hz a).and (opens_right hw b)).exists
  refine strip_left (domain_open c H) (frontier_column c H) hz hw ?_ (a.trans b.symm)
  rcases s with s | s
  · exact h.unique j (by rw [s]; exact j.between) (by rw [← s]; exact h.between)
  · exact h.unique j (by rw [← s]; exact h.between) (by rw [s]; exact j.between)

private theorem pay_unique (hz : z ∈ faces c H) (hw : w ∈ faces c H)
    (t : Ticket) (h : pay c z t) (j : pay c w t) : z = w := by
  rcases t with s | m | m | m
  · exact same_start hz hw h.1 j.1 (Or.inl (h.2.trans j.2.symm))
  · exact same_start hz hw h.1 j.1 (Or.inl (h.2.trans j.2.symm))
  · exact same_start hz hw h.1 j.1 (Or.inr (h.2.trans j.2.symm))
  · obtain ⟨a,hx,u⟩ := h
    obtain ⟨b,_,v⟩ := j
    obtain ⟨_,⟨hg,hf⟩,hl,hr⟩ := (((opens_right hz a).and (opens_right hw b)).and
      ((cross hx u v).and (cross hx v u))).exists
    exact strip_left (domain_open c H) (frontier_column c H) hz hw (hg.unique hf hl hr)
      (a.trans b.symm)

theorem faces_card (c : Trapezoid) (H : Finset Key) :
    (faces c H).card ≤ (tokens c H).card + 3 * (marks c H).card := by
  let M := marks c H
  have h : (faces c H).card ≤ ((tokens c H).disjSum (M.disjSum (M.disjSum M))).card :=
    card_charge (pay c) (fun _ hz => pay_exists hz) (fun _ hz _ hw => pay_unique hz hw)
  simp only [Finset.card_disjSum, M] at h
  omega

theorem child_count (c : Trapezoid) (H : Finset Key) :
    ((faces c H).card : ℝ) ≤ 32 * (1 + (H.card : ℝ) + unorderedPairCount H c.band.region) := by
  have h : (faces c H).card ≤ 2 + 26 * H.card + 6 * (pairs H c.band.region).card := by
    have := faces_card c H
    have := tokens_card c H
    have := marks_card c H
    omega
  unfold unorderedPairCount
  have h' : ((faces c H).card : ℝ) ≤ 2 + 26 * H.card + 6 * (pairs H c.band.region).card := by
    exact_mod_cast h
  linarith [Nat.cast_nonneg (α := ℝ) H.card, Nat.cast_nonneg (α := ℝ) (pairs H c.band.region).card]

end
end Lumii.PlaneCut.Wall
