import Lumii.Facet.ArcOrder

/-! Arrangement vertices on the two parts of the seven-disk boundary walk. -/

namespace Lumii.Facet

open Lumii.SphereChart

/-- All poles and pairwise rim intersections, not just those on the face. -/
def Vertex (x : Plane) : Prop :=
  x = pt 0 1 ∨ x = pt 0 (-1) ∨
  (∃ i, x = off i + pt 0 1 ∨ x = off i + pt 0 (-1)) ∨
  (‖x‖ = 1 ∧ ∃ i, dist x (off i) = 1) ∨
  ∃ i j, i ≠ j ∧ dist x (off i) = 1 ∧ dist x (off j) = 1

private theorem vertex_inside {x : Plane} (hx : ‖x‖ ≤ 1) (hv : Vertex x) :
    ‖x‖ = 1 ∧ (x = pt 0 1 ∨ x = pt 0 (-1) ∨ ∃ i, dist x (off i) = 1) := by
  rcases hv with h | h | ⟨i, h | h⟩ | ⟨hn, hi⟩ | ⟨i, j, hij, hi, hj⟩
  · exact ⟨by rw [h, ← (ray_north_iff (-1)).mpr rfl, norm_ray], .inl h⟩
  · exact ⟨by rw [h, ← (ray_south_iff 1).mpr rfl, norm_ray], .inr (.inl h)⟩
  · exact ((off_poles_outside i).1.not_ge (h ▸ hx)).elim
  · exact ((off_poles_outside i).2.not_ge (h ▸ hx)).elim
  · exact ⟨hn, .inr (.inr hi)⟩
  · exact (hij (directions_disjoint hx hi.le hj.le)).elim

private theorem vertex_of_rims {x : Plane} (i : Option (Fin 5))
    (h : ‖x‖ = 1 ∧ dist x (off i) = 1) : Vertex x :=
  .inr (.inr (.inr (.inl ⟨h.1, i, h.2⟩)))

theorem anchor_vertex (b : Bool) : Vertex (anchor b) :=
  vertex_of_rims none (anchor_spec b)

/-- Before insertion each anchor is in an old edge interior: on the central rim,
outside every peripheral disk, and not a pole of any old circle. -/
theorem anchor_old (b : Bool) :
    ‖anchor b‖ = 1 ∧ (∀ i : Fin 5, 1 < dist (anchor b) (peripheral i)) ∧
    anchor b ≠ pt 0 1 ∧ anchor b ≠ pt 0 (-1) ∧
    ∀ i : Fin 5, anchor b ≠ peripheral i + pt 0 1 ∧ anchor b ≠ peripheral i + pt 0 (-1) := by
  obtain ⟨hn, hd⟩ := anchor_spec b
  refine ⟨hn, added_cap_separation _ hn.le hd.le, ?_, ?_, ?_⟩
  · intro h
    have hc := anchor_coord_zero hn hd
    norm_num [h] at hc
  · intro h
    have hc := anchor_coord_zero hn hd
    norm_num [h] at hc
  · intro i
    exact ⟨fun h => (off_poles_outside (some i)).1.not_ge (h ▸ hn.le),
      fun h => (off_poles_outside (some i)).2.not_ge (h ▸ hn.le)⟩

theorem anchors_distinct : anchor true ≠ anchor false := by
  rw [← walk_start, ← walk_finish, Ne, walk_injective.eq_iff]
  exact (neg_lt_self span_pos).ne

private theorem endpoint_of_not_open {a b s : ℝ} (hc : s ∈ Set.Icc a b)
    (ho : s ∉ Set.Ioo a b) : s = a ∨ s = b := by
  rcases hc.1.eq_or_lt with h | h
  · exact .inl h.symm
  · exact .inr (hc.2.eq_or_lt.resolve_right fun h' => ho ⟨h, h'⟩)

theorem walk_added_iff {s : ℝ} (hs : s ∈ walkRange) :
    dist (walk s) added = 1 ↔ s = -span ∨ s = span := by
  constructor
  · intro hd
    apply endpoint_of_not_open hs
    intro ho
    have h := Set.mem_image_of_mem walk ho
    rw [walk_image_open] at h
    exact h.2.ne' hd
  · rintro (rfl | rfl)
    · rw [walk_start]
      exact (anchor_spec true).2
    · rw [walk_finish]
      exact (anchor_spec false).2

/-- The two endpoints are exactly the simultaneous contacts with this peripheral
rim and the central rim. Peripheral contact alone already forces the walk range. -/
theorem walk_endpoint_iff (i : Fin 5) (s : ℝ) :
    ‖walk s‖ = 1 ∧ dist (walk s) (peripheral i) = 1 ↔ s = enter i ∨ s = leave i := by
  rw [walk_peripheral_iff]
  have hr (hc : s ∈ Set.Icc (enter i) (leave i)) : s ∈ walkRange :=
    ⟨(neg_span_lt_enter i).le.trans hc.1, hc.2.trans (leave_lt_span i).le⟩
  constructor
  · rintro ⟨hn, hc⟩
    exact endpoint_of_not_open hc ((walk_central_iff (hr hc)).mp hn i)
  · intro he
    have hc : s ∈ Set.Icc (enter i) (leave i) := by
      rcases he with rfl | rfl
      · exact ⟨le_rfl, (enter_lt_leave i).le⟩
      · exact ⟨(enter_lt_leave i).le, le_rfl⟩
    refine ⟨(walk_central_iff (hr hc)).mpr ?_, hc⟩
    intro j hj
    have hij := directions_disjoint (norm_ray s).le (i := some i) (j := some j)
      ((ray_peripheral_closed i s).mpr hc) ((ray_peripheral_open j s).mpr hj).le
    rw [← Option.some.inj hij] at hj
    rcases he with rfl | rfl
    · exact lt_irrefl _ hj.1
    · exact lt_irrefl _ hj.2

theorem walk_endpoint (i : Fin 5) :
    (‖walk (enter i)‖ = 1 ∧ dist (walk (enter i)) (peripheral i) = 1) ∧
    (‖walk (leave i)‖ = 1 ∧ dist (walk (leave i)) (peripheral i) = 1) :=
  ⟨(walk_endpoint_iff i _).mpr (.inl rfl), (walk_endpoint_iff i _).mpr (.inr rfl)⟩

theorem walk_vertex_iff {s : ℝ} (hs : s ∈ walkRange) :
    Vertex (walk s) ↔
      s = -span ∨ s = span ∨ s = -1 ∨ s = 1 ∨ ∃ i, s = enter i ∨ s = leave i := by
  constructor
  · intro hv
    obtain ⟨hn, h | h | ⟨_ | i, hd⟩⟩ := vertex_inside (boundary_closed (walk_mem s)).1 hv
    · exact .inr (.inr (.inl ((walk_north_iff s).mp h)))
    · exact .inr (.inr (.inr (.inl ((walk_south_iff s).mp h))))
    · exact ((walk_added_iff hs).mp hd).imp_right Or.inl
    · exact .inr (.inr (.inr (.inr ⟨i, (walk_endpoint_iff i s).mp ⟨hn, hd⟩⟩)))
  · rintro (rfl | rfl | h | h | ⟨i, he⟩)
    · rw [walk_start]
      exact anchor_vertex true
    · rw [walk_finish]
      exact anchor_vertex false
    · exact .inl ((walk_north_iff s).mpr h)
    · exact .inr (.inl ((walk_south_iff s).mpr h))
    · exact vertex_of_rims (some i) ((walk_endpoint_iff i s).mpr he)

theorem baseWalk_vertex_iff {s : ℝ} (hs : s ∈ baseRange) :
    Vertex (baseWalk s) ↔ s = -span⁻¹ ∨ s = span⁻¹ := by
  constructor
  · intro hv
    have hn := (vertex_inside (boundary_closed (baseWalk_mem s)).1 hv).1
    exact endpoint_of_not_open hs fun ho => (baseWalk_norm_lt ho).ne hn
  · rintro (rfl | rfl)
    · rw [baseWalk_start]
      exact anchor_vertex false
    · rw [baseWalk_finish]
      exact anchor_vertex true

end Lumii.Facet
