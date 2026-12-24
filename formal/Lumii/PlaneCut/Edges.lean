import Lumii.PlanarCandidates

/-! Vertical and circular open edges. Each non-supporting key contributes
at most two distinct interior contacts, including a possible tangency. -/

open Lumii.SphereChart Lumii.PlanarCandidates

namespace Lumii.PlaneCut
noncomputable section

/-- `complete` permits a supporting rim along the entire edge. For all
other keys the contact list must contain every interior equality. -/
structure Edge where
  lo : ℝ
  hi : ℝ
  proper : lo < hi
  path : ℝ → Plane
  cont : ContinuousOn path (Set.Ioo lo hi)
  contacts : (Plane × ℝ) → Finset ℝ
  interior : ∀ k t, t ∈ contacts k → t ∈ Set.Ioo lo hi
  sparse : ∀ k, (contacts k).card ≤ 2
  complete : ∀ k : Plane × ℝ, (∀ t ∈ Set.Ioo lo hi, ‖path t - k.1‖ ^ 2 = k.2) ∨
    ∀ t ∈ Set.Ioo lo hi, ‖path t - k.1‖ ^ 2 = k.2 → t ∈ contacts k

def point (x y : ℝ) : Plane := WithLp.toLp 2 ![x, y]

def wallContacts (x lo hi : ℝ) (k : Plane × ℝ) : Finset ℝ := by
  classical
  exact ({k.1 1 + Real.sqrt (k.2 - (x - k.1 0)^2),
    k.1 1 - Real.sqrt (k.2 - (x - k.1 0)^2)} : Finset ℝ).filter
    (fun t => t ∈ Set.Ioo lo hi ∧ ‖point x t - k.1‖ ^ 2 = k.2)

theorem mem_wallContacts_iff (x lo hi : ℝ) (k : Plane × ℝ) (t : ℝ) :
    t ∈ wallContacts x lo hi k ↔
      t ∈ Set.Ioo lo hi ∧ ‖point x t - k.1‖ ^ 2 = k.2 := by
  classical
  simp only [wallContacts, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · exact And.right
  · intro ht
    refine ⟨?_, ht⟩
    have he : (x - k.1 0)^2 + (t - k.1 1)^2 = k.2 := by
      simpa [norm_sq_plane, point] using ht.2
    have hn : 0 ≤ k.2 - (x - k.1 0)^2 := by nlinarith [sq_nonneg (t - k.1 1)]
    have hs := Real.sq_sqrt hn
    have hh : t - k.1 1 = Real.sqrt (k.2 - (x - k.1 0)^2) ∨
        t - k.1 1 = -Real.sqrt (k.2 - (x - k.1 0)^2) :=
      (sq_eq_sq_iff_eq_or_eq_neg).mp (by nlinarith)
    rcases hh with hh | hh <;> [left; right] <;> linarith

def Edge.wall (x lo hi : ℝ) (h : lo < hi) : Edge where
  lo := lo
  hi := hi
  proper := h
  path := point x
  cont := by
    apply Continuous.continuousOn
    unfold point
    fun_prop
  contacts := wallContacts x lo hi
  interior := by
    intro k t ht
    exact (mem_wallContacts_iff x lo hi k t).mp ht |>.1
  sparse := by
    intro k
    classical
    exact (Finset.card_filter_le _ _).trans ((Finset.card_insert_le _ _).trans (by simp))
  complete := by
    intro k
    right
    intro t ht he
    exact (mem_wallContacts_iff x lo hi k t).mpr ⟨ht, he⟩

def arcPath (s : Plane × ℝ) (upper : Bool) (t : ℝ) : Plane :=
  point t (s.1 1 + (if upper then 1 else -1) *
    Real.sqrt (s.2 - (t - s.1 0)^2))

theorem arcPath_on (s : Plane × ℝ) (upper : Bool) (t : ℝ)
    (h : 0 ≤ s.2 - (t - s.1 0)^2) :
    ‖arcPath s upper t - s.1‖ ^ 2 = s.2 := by
  have hs := Real.sq_sqrt h
  cases upper <;> simp [arcPath, point, norm_sq_plane] <;> nlinarith

def arcContacts (s : Plane × ℝ) (upper : Bool) (lo hi : ℝ)
    (k : Plane × ℝ) : Finset ℝ := by
  classical
  exact if s = k then ∅ else
    ((pairPoints s k).filter (fun u =>
      u = arcPath s upper (u 0) ∧ u 0 ∈ Set.Ioo lo hi)).image (fun u => u 0)

theorem mem_arcContacts_iff (s : Plane × ℝ) (upper : Bool) (lo hi : ℝ)
    (hrad : ∀ t ∈ Set.Ioo lo hi, 0 ≤ s.2 - (t - s.1 0)^2)
    (k : Plane × ℝ) (t : ℝ) :
    t ∈ arcContacts s upper lo hi k ↔
      s ≠ k ∧ t ∈ Set.Ioo lo hi ∧ ‖arcPath s upper t - k.1‖ ^ 2 = k.2 := by
  classical
  by_cases hsk : s = k
  · simp [arcContacts, hsk]
  · rw [arcContacts, ite_eq_right hsk]
    simp only [Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨u, ⟨hu, he, hi⟩, hut⟩
      subst t
      exact ⟨hsk, hi, he ▸ (on_of_mem_pairPoints hu).2⟩
    · rintro ⟨_, ht, hk⟩
      refine ⟨arcPath s upper t, ⟨?_, ?_, ?_⟩, ?_⟩
      · exact mem_pairPoints_of_on hsk (arcPath_on s upper t (hrad t ht)) hk
      · simp [arcPath, point]
      · simpa [arcPath, point] using ht
      · simp [arcPath, point]

def Edge.arc (s : Plane × ℝ) (upper : Bool) (lo hi : ℝ) (h : lo < hi)
    (hrad : ∀ t ∈ Set.Ioo lo hi, 0 ≤ s.2 - (t - s.1 0)^2) : Edge where
  lo := lo
  hi := hi
  proper := h
  path := arcPath s upper
  cont := by
    apply Continuous.continuousOn
    unfold arcPath point
    fun_prop
  contacts := arcContacts s upper lo hi
  interior := by
    intro k t ht
    exact ((mem_arcContacts_iff s upper lo hi hrad k t).mp ht).2.1
  sparse := by
    intro k
    classical
    by_cases hsk : s = k
    · simp [arcContacts, hsk]
    · simp only [arcContacts, ite_eq_right hsk]
      exact (Finset.card_image_le.trans (Finset.card_filter_le _ _)).trans
        (card_pairPoints_le s k)
  complete := by
    intro k
    by_cases hsk : s = k
    · left
      intro t ht
      rw [← hsk]
      exact arcPath_on s upper t (hrad t ht)
    · right
      intro t ht he
      exact (mem_arcContacts_iff s upper lo hi hrad k t).mpr ⟨hsk, ht, he⟩

end
end Lumii.PlaneCut
