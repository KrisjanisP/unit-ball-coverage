import Lumii.PlaneCut.Extrema
import Lumii.PlaneCut.Band
import Lumii.PlaneCut.Stationary
import Lumii.PlaneCut.Radial

/-!
The finite conflict test for horizontal and circular bands. The list
contains at most eleven points, including corners on collapsed end
fibres. It only needs to attain an extremal value once: when the query
and a circular side are concentric, a corner suffices for that side.
-/

open Set Lumii.SphereChart

namespace Lumii.PlaneCut
noncomputable section
open scoped Classical

inductive Side
  | flat (y : ℝ)
  | arc (s : Plane × ℝ) (upper : Bool)

def Side.height : Side → ℝ → ℝ
  | .flat y, _ => y
  | .arc s u, t => arcPath s u t 1

def Side.defined (b : Band) : Side → Prop
  | .flat _ => True
  | .arc s _ => ∀ t ∈ Icc b.lo b.hi, 0 ≤ s.2 - (t - s.1 0)^2

def Side.sites (z : Plane) : Side → Finset Plane
  | .flat y => {point (z 0) y}
  | .arc s _ => if z = s.1 then ∅ else radial s z

structure Trapezoid where
  band : Band
  bottom : Side
  top : Side
  lower : band.lower = bottom.height
  upper : band.upper = top.height
  bottom_defined : bottom.defined band
  top_defined : top.defined band

namespace Trapezoid

def endSites (b : Band) (z : Plane) (x : ℝ) : Finset Plane :=
  {point x (b.lower x), point x (b.upper x), point x (z 1)}

def raw (c : Trapezoid) (z : Plane) : Finset Plane :=
  insert z ((endSites c.band z c.band.lo ∪ endSites c.band z c.band.hi) ∪
    (c.bottom.sites z ∪ c.top.sites z))

def tests (c : Trapezoid) (z : Plane) : Finset Plane :=
  (c.raw z).filter (· ∈ c.band.closed)

theorem test_count (c : Trapezoid) (z : Plane) : (c.tests z).card ≤ 11 := by
  have hside (s : Side) : (s.sites z).card ≤ 2 := by
    cases s with
    | flat y => simp [Side.sites]
    | arc s _ =>
      rw [Side.sites]
      split
      · simp
      · exact card_radial_le s z
  have hend (x : ℝ) : (endSites c.band z x).card ≤ 3 := by
    unfold endSites
    apply (Finset.card_insert_le _ _).trans
    apply Nat.succ_le_succ
    exact (Finset.card_insert_le _ _).trans (by simp)
  unfold tests raw
  refine (Finset.card_filter_le _ _).trans ((Finset.card_insert_le _ _).trans ?_)
  apply Nat.succ_le_succ
  exact (Finset.card_union_le _ _).trans (Nat.add_le_add
    ((Finset.card_union_le _ _).trans (Nat.add_le_add (hend _) (hend _)))
    ((Finset.card_union_le _ _).trans (Nat.add_le_add (hside _) (hside _))))

private theorem restrict_extreme {D : Set Plane} {z p : Plane} {l r t : ℝ}
    (he : IsExtrOn (fun x => ‖x - z‖ ^ 2) D p)
    (g : ℝ → Plane) (hg : ∀ u ∈ Icc l r, g u ∈ D)
    (ht : t ∈ Ioo l r) (hp : g t = p) :
    IsLocalExtr (fun x => ‖g x - z‖ ^ 2) t := by
  subst p
  have h : IsExtrOn (fun x => ‖g x - z‖ ^ 2) (Icc l r) t := by
    rcases he with h | h
    · exact Or.inl (isMinOn_iff.mpr fun x hx => isMinOn_iff.mp h _ (hg x hx))
    · exact Or.inr (isMaxOn_iff.mpr fun x hx => isMaxOn_iff.mp h _ (hg x hx))
  exact h.isLocalExtr (Icc_mem_nhds ht.1 ht.2)

private theorem coordinates (p : Plane) : point (p 0) (p 1) = p := by
  ext i
  fin_cases i <;> simp [point]

private theorem at_end {b : Band} {p z : Plane}
    (hp : p ∈ b.closed) (he : IsExtrOn (fun x => ‖x - z‖^2) b.closed p) :
    p ∈ endSites b z (p 0) := by
  obtain ⟨hl, hr, hb, ht⟩ := hp
  have h : p 1 = b.lower (p 0) ∨ p 1 = b.upper (p 0) ∨ p 1 = z 1 := by
    rcases hb.eq_or_lt with h | h
    · exact Or.inl h.symm
    rcases ht.eq_or_lt with hh | hh
    · exact Or.inr (Or.inl hh)
    exact Or.inr (Or.inr (vertical_stationary (restrict_extreme he (point (p 0))
      (fun _ hu => ⟨hl, hr, hu.1, hu.2⟩) ⟨h, hh⟩ (coordinates p))))
  simp only [endSites, Finset.mem_insert, Finset.mem_singleton]
  rcases h with h | h | h
  · left; rw [← h, coordinates]
  · right; left; rw [← h, coordinates]
  · right; right; rw [← h, coordinates]

private theorem side_extreme {c : Trapezoid} {p z : Plane} {s : Side}
    (he : IsExtrOn (fun x => ‖x - z‖^2) c.band.closed p)
    (ht : p 0 ∈ Ioo c.band.lo c.band.hi)
    (hs : s.defined c.band) (py : p 1 = s.height (p 0))
    (hgraph : ∀ x ∈ Icc c.band.lo c.band.hi, point x (s.height x) ∈ c.band.closed)
    (hcorner : point c.band.lo (s.height c.band.lo) ∈ c.raw z)
    (hsub : s.sites z ⊆ c.raw z) :
    ∃ q ∈ c.tests z, ‖q - z‖^2 = ‖p - z‖^2 := by
  have hp : point (p 0) (s.height (p 0)) = p := by rw [← py, coordinates]
  have mem : p ∈ c.band.closed := hp ▸ hgraph (p 0) ⟨ht.1.le, ht.2.le⟩
  have localEx := restrict_extreme he (fun x => point x (s.height x)) hgraph ht hp
  cases s with
  | flat y =>
    have eq : p 0 = z 0 := horizontal_stationary (y := y) localEx
    refine ⟨p, Finset.mem_filter.mpr ⟨hsub ?_, mem⟩, rfl⟩
    rw [Side.sites, Finset.mem_singleton, ← eq]
    exact hp.symm
  | arc s u =>
    have hrad : ∀ x ∈ Icc c.band.lo c.band.hi, 0 ≤ s.2 - (x - s.1 0)^2 := hs
    change arcPath s u (p 0) = p at hp
    by_cases hz : z = s.1
    · subst z
      have hl : c.band.lo ∈ Icc c.band.lo c.band.hi := ⟨le_rfl, c.band.proper.le⟩
      refine ⟨arcPath s u c.band.lo, Finset.mem_filter.mpr
        ⟨hcorner, hgraph _ hl⟩, ?_⟩
      have h := arcPath_on s u (p 0) (hrad _ ⟨ht.1.le, ht.2.le⟩)
      rw [hp] at h
      exact (arcPath_on s u _ (hrad _ hl)).trans h.symm
    · have h := radial_stationary (upper := u) hz (branch_positive hrad ht) localEx
      rw [hp] at h
      exact ⟨p, Finset.mem_filter.mpr ⟨hsub (by simpa [Side.sites, hz] using h), mem⟩, rfl⟩

theorem attain_extreme (c : Trapezoid) (z p : Plane) (hp : p ∈ c.band.closed)
    (he : IsExtrOn (fun x => ‖x - z‖^2) c.band.closed p) :
    ∃ q ∈ c.tests z, ‖q - z‖^2 = ‖p - z‖^2 := by
  have self : p ∈ c.raw z → ∃ q ∈ c.tests z, ‖q - z‖^2 = ‖p - z‖^2 :=
    fun h => ⟨p, Finset.mem_filter.mpr ⟨h, hp⟩, rfl⟩
  have endMem := at_end hp he
  obtain ⟨hl, hr, hb, ht⟩ := hp
  rcases hl.eq_or_lt with h | hl
  · rw [← h] at endMem
    exact self (Finset.mem_insert_of_mem
      (Finset.mem_union_left _ (Finset.mem_union_left _ endMem)))
  rcases hr.eq_or_lt with h | hr
  · rw [h] at endMem
    exact self (Finset.mem_insert_of_mem
      (Finset.mem_union_left _ (Finset.mem_union_right _ endMem)))
  rcases hb.eq_or_lt with h | hb
  · refine side_extreme he ⟨hl, hr⟩ c.bottom_defined (by rw [← c.lower, h])
      ?_ ?_ (fun _ hm => Finset.mem_insert_of_mem
        (Finset.mem_union_right _ (Finset.mem_union_left _ hm)))
    · intro x hx
      rw [← c.lower]
      exact ⟨hx.1, hx.2, le_rfl, c.band.gap_closed hx⟩
    · rw [← c.lower]
      simp [raw, endSites]
  rcases ht.eq_or_lt with h | ht
  · refine side_extreme he ⟨hl, hr⟩ c.top_defined (by rw [← c.upper, h])
      ?_ ?_ (fun _ hm => Finset.mem_insert_of_mem
        (Finset.mem_union_right _ (Finset.mem_union_right _ hm)))
    · intro x hx
      rw [← c.upper]
      exact ⟨hx.1, hx.2, c.band.gap_closed hx, le_rfl⟩
    · rw [← c.upper]
      simp [raw, endSites]
  have hi : p ∈ c.band.region := ⟨hl, hr, hb, ht⟩
  have hn := c.band.isOpen.mem_nhds hi
  have hn' : c.band.closed ∈ nhds p :=
    Filter.mem_of_superset hn (by rw [← c.band.closure_eq]; exact subset_closure)
  exact self (by rw [interior_stationary (he.isLocalExtr hn')]; exact Finset.mem_insert_self _ _)

def reaches (c : Trapezoid) (k : Plane × ℝ) : Prop :=
  (∃ x ∈ c.tests k.1, ‖x - k.1‖^2 < k.2) ∧ (∃ y ∈ c.tests k.1, k.2 < ‖y - k.1‖^2)

theorem reaches_iff (c : Trapezoid) {F : Finset (Plane × ℝ)} {k : Plane × ℝ}
    (hk : k ∈ F) (hp : 0 < k.2) : c.reaches k ↔ k ∈ conflicts F c.band.region := by
  have hn : c.band.closed.Nonempty := by
    rw [← c.band.closure_eq]
    exact ⟨_, subset_closure c.band.probe_mem⟩
  have hc : ContinuousOn (fun x : Plane => ‖x - k.1‖^2) c.band.closed :=
    ((continuous_id.sub continuous_const).norm.pow 2).continuousOn
  obtain ⟨x, hx, hmin⟩ := c.band.compact.exists_isMinOn hn hc
  obtain ⟨y, hy, hmax⟩ := c.band.compact.exists_isMaxOn hn hc
  obtain ⟨u, hu, he⟩ := c.attain_extreme k.1 x hx (Or.inl hmin)
  obtain ⟨v, hv, hf⟩ := c.attain_extreme k.1 y hy (Or.inr hmax)
  symm
  apply conflicts_iff_sample_straddles hk hp c.band.isOpen c.band.preconnected (c.tests k.1)
  · rw [c.band.closure_eq]
    exact fun _ h => (Finset.mem_filter.mp h).2
  · rw [c.band.closure_eq]
    exact ⟨u, hu, fun a ha => he.le.trans (isMinOn_iff.mp hmin a ha)⟩
  · rw [c.band.closure_eq]
    exact ⟨v, hv, fun a ha => (isMaxOn_iff.mp hmax a ha).trans hf.ge⟩

end Trapezoid
end
end Lumii.PlaneCut
