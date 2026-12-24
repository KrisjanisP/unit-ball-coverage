import Lumii.PlaneCut.Wall.Fibre

/-! Open arc domains, their stopping columns, and the number of arc strips. -/

open Set Filter Topology

namespace Lumii.PlaneCut.Wall
noncomputable section
open scoped Classical

theorem arc_open (c : Trapezoid) (H : Finset Key) (s : Side) :
    IsOpen (arcDomain c H s) := by
  let stops := ((breaks c H).filter fun z => z.1 = s).image Prod.snd
  have mem_stops (y : ℝ) : y ∈ stops ↔ (s,y) ∈ breaks c H := by
    simp only [stops, Finset.mem_image]
    constructor
    · rintro ⟨⟨t,a⟩,hz,he⟩
      obtain ⟨hb,ht⟩ := Finset.mem_filter.mp hz
      change t = s at ht
      change a = y at he
      subst t
      subst a
      exact hb
    · intro hb
      exact ⟨(s,y),Finset.mem_filter.mpr ⟨hb,rfl⟩,rfl⟩
  refine isOpen_iff_mem_nhds.mpr ?_
  intro x hx
  have hpos := (inner_info hx.1).1.regular hx.1.2.1
    (fun hm => hx.2 (Finset.mem_union_left _ hm))
  have hr : ∀ᶠ y in 𝓝 x, 0 < rad s y :=
    (isOpen_lt continuous_const (rad_cont s)).mem_nhds hpos
  have hclear : x ∈ (↑stops : Set ℝ)ᶜ := fun h => hx.2 ((mem_stops x).mp h)
  filter_upwards [isOpen_Ioo.mem_nhds hx.1.2.1, hr,
    (isOpen_lt c.band.lower_cont (height_cont s)).mem_nhds hx.1.2.2.2.1,
    (isOpen_lt (height_cont s) c.band.upper_cont).mem_nhds hx.1.2.2.2.2,
    stops.isClosed.isOpen_compl.mem_nhds hclear] with y hy hp hl hu hm
  exact ⟨⟨hx.1.1,hy,hp.le,hl,hu⟩,fun hb => hm ((mem_stops y).mpr hb)⟩

theorem arc_stop (c : Trapezoid) (H : Finset Key) (s : Side) (x : ℝ)
    (h : x ∈ closure (arcDomain c H s)) (hn : x ∉ arcDomain c H s) :
    x = c.band.lo ∨ x = c.band.hi ∨ (s,x) ∈ breaks c H := by
  have hwithin : x ∈ Icc c.band.lo c.band.hi :=
    closure_minimal (s := arcDomain c H s) (fun _ hy => Ioo_subset_Icc_self hy.1.2.1)
      isClosed_Icc h
  rcases hwithin.1.eq_or_lt with he | hlo
  · exact Or.inl he.symm
  rcases hwithin.2.eq_or_lt with he | hhi
  · exact Or.inr (Or.inl he)
  right; right
  by_contra hb
  obtain ⟨y,hy⟩ := (mem_closure_iff_frequently.mp h).exists
  have ⟨hy',hbot,htop⟩ := inner_info hy.1
  have le {a b : ℝ → ℝ} (ha : Continuous a) (hc : Continuous b)
      (hl : ∀ y ∈ arcDomain c H s, a y ≤ b y) : a x ≤ b x :=
    closure_minimal (s := arcDomain c H s) (fun y hy => hl y hy) (isClosed_le ha hc) h
  have hx : AtHeight c H x s :=
    ⟨hy'.token,le continuous_const (rad_cont s) (fun _ j => j.1.2.2.1),
      le c.band.lower_cont (height_cont s) (fun _ j => j.1.2.2.2.1.le),
      le (height_cont s) c.band.upper_cont (fun _ j => j.1.2.2.2.2.le)⟩
  have only := hx.alone ⟨hlo,hhi⟩ (fun hm => hb (Finset.mem_union_left _ hm)) hbot htop
  have hl : c.band.lower x < s.height x := by
    refine hx.lower.lt_of_ne (fun he => hbot (only _ bottom_mem
      (rad_pos c.bottom_defined ⟨hlo,hhi⟩).le ?_))
    rw [c.lower] at he
    exact he.symm
  have hu : s.height x < c.band.upper x := by
    refine hx.upper.lt_of_ne (fun he => htop (only _ top_mem
      (rad_pos c.top_defined ⟨hlo,hhi⟩).le ?_))
    rwa [c.upper] at he
  exact hn ⟨⟨hx.token,⟨hlo,hhi⟩,hx.active,hl,hu⟩,hb⟩

theorem arc_frontier (c : Trapezoid) (H : Finset Key) (s : Side) :
    ∀ x ∈ closure (arcDomain c H s), x ∉ arcDomain c H s → x ∈ columns c H := by
  intro x hx hn
  rcases arc_stop c H s x hx hn with rfl | rfl | hb
  · exact Finset.mem_insert_self _ _
  · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  · exact break_column hb

theorem arcs_card (c : Trapezoid) (H : Finset Key) :
    (arcs c H).card ≤ (tokens c H).card + (breaks c H).card := by
  let ticket : Strip Side → Side × ℝ := fun z => (z.1,z.2.1)
  have hinj : Set.InjOn ticket (arcs c H : Set (Strip Side)) := by
    intro z hz w hw he
    exact strip_left (arc_open c H) (arc_frontier c H) hz hw
      (congrArg (fun p : Side × ℝ => p.1) he) (congrArg (fun p : Side × ℝ => p.2) he)
  have hsub : (arcs c H).image ticket ⊆
      (tokens c H ×ˢ {c.band.lo}) ∪ breaks c H := by
    intro p hp
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hp
    have hs := strip_spec (arc_open c H) (arc_frontier c H) hz
    have hc := strip_closed (arc_open c H) (arc_frontier c H) hz
    rcases arc_stop c H z.1 z.2.1 (hc ⟨le_rfl,hs.1.le⟩) hs.2.1 with h | h | h
    · exact Finset.mem_union_left _ (Finset.mem_product.mpr
        ⟨(mem_strips.mp hz).1,Finset.mem_singleton.mpr h⟩)
    · obtain ⟨y,hy⟩ := exists_between hs.1
      have hband := (hs.2.2.2 hy).1.2.1
      exact ((h ▸ hy.1).not_gt hband.2).elim
    · exact Finset.mem_union_right _ h
  rw [← Finset.card_image_of_injOn hinj]
  exact (Finset.card_le_card hsub).trans (by
    simpa only [Finset.card_product, Finset.card_singleton, mul_one] using
      Finset.card_union_le (tokens c H ×ˢ {c.band.lo}) (breaks c H))

end
end Lumii.PlaneCut.Wall
