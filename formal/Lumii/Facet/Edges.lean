import Lumii.Facet.Vertices
import Lumii.Facet.Chords

/-! The thirteen old-circle edges of the walk from the upper to the lower anchor. -/

namespace Lumii.Facet

open Lumii.SphereChart

noncomputable section

def stop : Fin 14 → ℝ :=
  ![-span, enter 2, leave 2, -1, enter 1, leave 1, enter 0, leave 0,
    enter 4, leave 4, 1, enter 3, leave 3, span]

def owner : Fin 13 → Option (Fin 5) :=
  ![none, some 2, none, none, some 1, none, some 0, none, some 4, none, none, some 3, none]

/-- In the old arrangement `none` is the central circle, not the added circle. -/
def old : Option (Fin 5) → Plane
  | none => 0
  | some i => peripheral i

theorem strictMono_stop : StrictMono stop := by
  rw [Fin.strictMono_iff_lt_succ]
  simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
  exact arc_order

private theorem stop_mem (k : Fin 14) : stop k ∈ walkRange :=
  ⟨strictMono_stop.monotone (Fin.zero_le k), strictMono_stop.monotone (Fin.le_last k)⟩

private theorem arc_mem (i : Fin 13) {s : ℝ} (hs : s ∈ Set.Icc (stop i.castSucc) (stop i.succ)) :
    s ∈ walkRange :=
  ⟨(stop_mem i.castSucc).1.trans hs.1, hs.2.trans (stop_mem i.succ).2⟩

private def peripheralArc : Fin 5 → Fin 13 := ![6, 4, 1, 11, 8]

private theorem owner_some : ∀ (i : Fin 13) (j : Fin 5), owner i = some j ↔ i = peripheralArc j := by
  decide

private theorem peripheral_stops (j : Fin 5) :
    stop (peripheralArc j).castSucc = enter j ∧ stop (peripheralArc j).succ = leave j := by
  fin_cases j <;> exact ⟨rfl, rfl⟩

private theorem stop_cases : ∀ k : Fin 14, k = 0 ∨ k = 13 ∨ k = 3 ∨ k = 10 ∨
    ∃ j, k = (peripheralArc j).castSucc ∨ k = (peripheralArc j).succ := by
  decide

theorem vertex_stop (k : Fin 14) : Vertex (walk (stop k)) := by
  apply (walk_vertex_iff (stop_mem k)).mpr
  rcases stop_cases k with rfl | rfl | rfl | rfl | ⟨j, h⟩
  · exact .inl rfl
  · exact .inr (.inl rfl)
  · exact .inr (.inr (.inl rfl))
  · exact .inr (.inr (.inr (.inl rfl)))
  · refine .inr (.inr (.inr (.inr ⟨j, ?_⟩)))
    rcases h with rfl | rfl
    · exact .inl (peripheral_stops j).1
    · exact .inr (peripheral_stops j).2

theorem interior_free (i : Fin 13) {s : ℝ} (hs : s ∈ Set.Ioo (stop i.castSucc) (stop i.succ)) :
    ¬Vertex (walk s) := by
  have hne (k : Fin 14) : s ≠ stop k := by
    rintro rfl
    have h₁ : i.val < k.val := strictMono_stop.lt_iff_lt.mp hs.1
    have h₂ : k.val < i.val + 1 := strictMono_stop.lt_iff_lt.mp hs.2
    exact h₁.not_ge (Nat.le_of_lt_succ h₂)
  rw [walk_vertex_iff (arc_mem i (Set.Ioo_subset_Icc_self hs))]
  rintro (h | h | h | h | ⟨j, h | h⟩)
  · exact hne 0 h
  · exact hne 13 h
  · exact hne 3 h
  · exact hne 10 h
  · exact hne (peripheralArc j).castSucc (h.trans (peripheral_stops j).1.symm)
  · exact hne (peripheralArc j).succ (h.trans (peripheral_stops j).2.symm)

theorem arc_support (i : Fin 13) {s : ℝ} (hs : s ∈ Set.Icc (stop i.castSucc) (stop i.succ)) :
    dist (walk s) (old (owner i)) = 1 := by
  cases ho : owner i with
  | some j =>
    apply (walk_peripheral_iff j s).mpr
    rw [(owner_some i j).mp ho, (peripheral_stops j).1, (peripheral_stops j).2] at hs
    exact hs
  | none =>
    rw [old, dist_zero_right, walk_central_iff (arc_mem i hs)]
    intro j hj
    rw [← (peripheral_stops j).1, ← (peripheral_stops j).2] at hj
    have hij := Fin.castSucc_lt_succ_iff.mp (strictMono_stop.lt_iff_lt.mp (hs.1.trans_lt hj.2))
    have hji := Fin.castSucc_lt_succ_iff.mp (strictMono_stop.lt_iff_lt.mp (hj.1.trans_le hs.2))
    have h : none = some j := ho.symm.trans ((owner_some i j).mpr (le_antisymm hij hji))
    cases h

private theorem vertex_of_old {x : Plane} {i j : Option (Fin 5)} (hne : i ≠ j)
    (hi : dist x (old i) = 1) (hj : dist x (old j) = 1) : Vertex x := by
  cases i <;> cases j
  · exact (hne rfl).elim
  · rename_i j
    rw [old, dist_zero_right] at hi
    exact .inr (.inr (.inr (.inl ⟨hi, some j, hj⟩)))
  · rename_i i
    rw [old, dist_zero_right] at hj
    exact .inr (.inr (.inr (.inl ⟨hj, some i, hi⟩)))
  · exact .inr (.inr (.inr (.inr ⟨_, _, hne, hi, hj⟩)))

theorem arc_unique (i : Fin 13) {s : ℝ} (hs : s ∈ Set.Ioo (stop i.castSucc) (stop i.succ))
    (j : Option (Fin 5)) : dist (walk s) (old j) = 1 ↔ j = owner i := by
  have ho := arc_support i (Set.Ioo_subset_Icc_self hs)
  constructor
  · exact fun hj => by_contra fun hne => interior_free i hs (vertex_of_old hne hj ho)
  · rintro rfl
    exact ho

theorem arcs_cover (s : ℝ) (hs : s ∈ walkRange) :
    ∃ i : Fin 13, s ∈ Set.Icc (stop i.castSucc) (stop i.succ) := by
  by_contra h
  have step (i : Fin 13) (hi : stop i.castSucc ≤ s) : stop i.succ < s :=
    lt_of_not_ge fun h' => h ⟨i, hi, h'⟩
  have hall : ∀ k : Fin 14, stop k ≤ s := Fin.induction hs.1 fun i hi => (step i hi).le
  exact (step 12 (hall _)).not_ge hs.2

theorem concave_order : (List.ofFn owner).filterMap id = [2, 1, 0, 4, 3] := by
  decide

end
end Lumii.Facet
