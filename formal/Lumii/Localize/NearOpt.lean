import Lumii.Localize.NearCount
import Lumii.ScoreBound.Model

/-!
Maximize a monotone score on the caught labels, breaking ties by distance
to the query. Every such optimum belongs to the finite menu.
-/

namespace Lumii.Localize.Nearest

noncomputable section

open Lumii.ScoreBound

variable {E ι : Type} [NormedAddCommGroup E] [Fintype ι]

def caught (p : ι → E) (r : ι → ℝ) (x : E) : Finset ι :=
  Finset.univ.filter fun i => dist x (p i) ≤ r i

theorem caught_unit (p : ι → E) (x : E) :
    caught p (fun _ => 1) x = captured p x := rfl

def Optimal (p : ι → E) (r : ι → ℝ) (s : E) (F : Finset ι → ℝ) (x : E) : Prop :=
  (∀ y, F (caught p r y) ≤ F (caught p r x)) ∧
    ∀ y, F (caught p r y) = F (caught p r x) → dist s x ≤ dist s y

variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem menu_dominance (p : ι → E) (r : ι → ℝ) (s t : E) :
    ∃ x ∈ menu p r s Finset.univ, caught p r t ⊆ caught p r x ∧
      dist s x ≤ dist s t ∧ (x ≠ t → dist s x < dist s t) := by
  have ht : t ∈ lens p r (caught p r t) := fun _ hi => (Finset.mem_filter.mp hi).2
  obtain ⟨x, hx, hc⟩ := menu_dominates (s := s) ht
  have hlt : x ≠ t → dist s x < dist s t := fun h =>
    lt_of_not_ge fun hle => h (hc.2 t ht hle).symm
  refine ⟨x, ?_, ?_, ?_, hlt⟩
  · rcases hx with h | ⟨J, _, hJ⟩
    · exact Or.inl h
    · exact Or.inr ⟨J, Finset.subset_univ J, hJ⟩
  · exact fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ i, hc.1 i hi⟩
  · by_cases h : x = t
    · rw [h]
    exact (hlt h).le

theorem exists_optimal (p : ι → E) (r : ι → ℝ) (s : E) (F : Finset ι → ℝ)
    (hm : Monotone F) : ∃ x, Optimal p r s F x := by
  let M := menu p r s Finset.univ
  let f := fun y => F (caught p r y)
  have hM : M.Finite := menu_finite p r s Finset.univ
  obtain ⟨a, ha, hmax⟩ := M.exists_max_image f hM ⟨s, Or.inl rfl⟩
  let W := {y ∈ M | f y = f a}
  have hW : W.Finite := hM.subset fun _ hy => hy.1
  obtain ⟨x, hx, hmin⟩ := W.exists_min_image (dist s) hW ⟨a, ha, rfl⟩
  refine ⟨x, ?_, ?_⟩
  · intro y
    obtain ⟨z, hz, hsub, _⟩ := menu_dominance p r s y
    exact (hm hsub).trans ((hmax z hz).trans hx.2.ge)
  · intro y heq
    obtain ⟨z, hz, hsub, hdist, _⟩ := menu_dominance p r s y
    have hza : f z = f a := le_antisymm (hmax z hz) ((heq.trans hx.2).ge.trans (hm hsub))
    exact (hmin z ⟨hz, hza⟩).trans hdist

theorem Optimal.mem_menu {p : ι → E} {r : ι → ℝ} {s x : E} {F : Finset ι → ℝ}
    (hx : Optimal p r s F x) (hm : Monotone F) : x ∈ menu p r s Finset.univ := by
  obtain ⟨z, hz, hsub, _, hlt⟩ := menu_dominance p r s x
  have hle := hx.2 z (le_antisymm (hx.1 z) (hm hsub))
  have heq : z = x := by_contra fun h => (hlt h).not_ge hle
  exact heq ▸ hz

theorem missed_weight (p : ι → E) (r : ι → ℝ) (w : ι → ℝ) (s x : E)
    (hw : ∀ i, 0 ≤ w i) (hx : Optimal p r s (fun B => prize B w) x) :
    x ∈ menu p r s Finset.univ ∧ prize (misses p r x) w ≤ prize (misses p r s) w := by
  have hm : Monotone (fun B => prize B w) := fun _ _ h =>
    Finset.sum_le_sum_of_subset_of_nonneg h fun i _ _ => hw i
  have hpart (y : E) : prize (caught p r y) w + prize (misses p r y) w = ∑ i, w i := by
    simpa only [prize, caught, misses, not_le] using
      Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => dist y (p i) ≤ r i) w
  refine ⟨hx.mem_menu hm, ?_⟩
  apply le_of_add_le_add_left (a := prize (caught p r s) w)
  exact (add_le_add_left (hx.1 s) _).trans ((hpart x).trans (hpart s).symm).le

end

end Lumii.Localize.Nearest
