import Lumii.PlaneCut.Wall.FiniteRuns
import Lumii.PlaneCut.Wall.Rank

/-! Finite interval records and generic enumeration and counting lemmas. -/

open Set

namespace Lumii.PlaneCut.Wall
noncomputable section
open scoped Classical

variable {α β γ : Type}

def emit [Rank α] (S : Finset α) (f : ↥S → β) := (Listing.enumerate S.attach).map f

@[simp] theorem emit_length [Rank α] (S : Finset α) (f : ↥S → β) :
    (emit S f).length = S.card := by simp [emit]

theorem emit_iff [Rank α] {S : Finset α} {f : ↥S → β} {a : β} :
    a ∈ emit S f ↔ ∃ z, f z = a := by simp [emit]

theorem emit_disjoint [Rank α] {S : Finset α} {f : ↥S → β} {R : β → Set γ}
    (h : ∀ z w, ∀ x ∈ R (f z), x ∈ R (f w) → z = w) :
    ((emit S f).map R).Pairwise Disjoint := by
  rw [emit, List.map_map, List.pairwise_map]
  exact (Listing.nodup S.attach).pairwise_of_forall_ne (fun z _ w _ hn =>
    disjoint_left.mpr fun x hx hy => hn (h z w x hx hy))

/-- Every record has some ticket and each ticket can pay for only one record. -/
theorem card_charge {S : Finset α} {T : Finset β} (pay : α → β → Prop)
    (exists_pay : ∀ z ∈ S, ∃ t ∈ T, pay z t)
    (unique : ∀ z ∈ S, ∀ w ∈ S, ∀ t, pay z t → pay w t → z = w) :
    S.card ≤ T.card := by
  have h : ∀ z : ↥S, ∃ t : ↥T, pay z t := by
    rintro ⟨z,hz⟩
    obtain ⟨t,ht,he⟩ := exists_pay z hz
    exact ⟨⟨t,ht⟩,he⟩
  choose f hf using h
  have inj : Function.Injective f := by
    intro a b he
    exact Subtype.ext (unique a a.property b b.property _ (hf a) (by rw [he]; exact hf b))
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f inj

abbrev Strip (α : Type*) := α × ℝ × ℝ

/-- The product already supplies two columns. Check the intervening
columns directly instead of constructing all possible spans again. -/
def strips (S : Finset α) (X : Finset ℝ) (U : α → Set ℝ) : Finset (Strip α) :=
  (S ×ˢ (X ×ˢ X)).filter (fun z =>
    z.2.1 < z.2.2 ∧ z.2.1 ∉ U z.1 ∧ z.2.2 ∉ U z.1 ∧
    (z.2.1 + z.2.2) / 2 ∈ U z.1 ∧
    ∀ x ∈ X, x ∈ Ioo z.2.1 z.2.2 → x ∈ U z.1)

variable {S : Finset α} {X : Finset ℝ} {U : α → Set ℝ} {z : Strip α}

theorem mem_strips : z ∈ strips S X U ↔ z.1 ∈ S ∧ z.2 ∈ spans X (U z.1) := by
  simp only [strips, Finset.mem_filter, Finset.mem_product, spans]
  tauto

theorem strip_spec (ho : ∀ i, IsOpen (U i))
    (hf : ∀ i, ∀ x ∈ closure (U i), x ∉ U i → x ∈ X)
    (hz : z ∈ strips S X U) :
    z.2.1 < z.2.2 ∧ z.2.1 ∉ U z.1 ∧ z.2.2 ∉ U z.1 ∧ Ioo z.2.1 z.2.2 ⊆ U z.1 := by
  have hp := (mem_strips.mp hz).2
  rw [spans_eq (ho _) (hf _)] at hp
  exact (Finset.mem_filter.mp hp).2

theorem strip_closed (ho : ∀ i, IsOpen (U i))
    (hf : ∀ i, ∀ x ∈ closure (U i), x ∉ U i → x ∈ X)
    (hz : z ∈ strips S X U) :
    Icc z.2.1 z.2.2 ⊆ closure (U z.1) := by
  obtain ⟨h,_,_,hs⟩ := strip_spec ho hf hz
  rw [← closure_Ioo h.ne]
  exact closure_mono hs

theorem strip_unique {w : Strip α} {x : ℝ} (ho : ∀ i, IsOpen (U i))
    (hf : ∀ i, ∀ x ∈ closure (U i), x ∉ U i → x ∈ X)
    (hz : z ∈ strips S X U) (hw : w ∈ strips S X U)
    (he : z.1 = w.1) (hx : x ∈ Ioo z.2.1 z.2.2) (hy : x ∈ Ioo w.2.1 w.2.2) : z = w := by
  have h := (mem_strips.mp hz).2
  have k := (mem_strips.mp hw).2
  rw [he, spans_eq (ho _) (hf _)] at h
  rw [spans_eq (ho _) (hf _)] at k
  exact Prod.ext he (run_unique h k hx hy)

theorem strip_left {w : Strip α} (ho : ∀ i, IsOpen (U i))
    (hf : ∀ i, ∀ x ∈ closure (U i), x ∉ U i → x ∈ X)
    (hz : z ∈ strips S X U) (hw : w ∈ strips S X U)
    (he : z.1 = w.1) (hx : z.2.1 = w.2.1) : z = w := by
  have h := (mem_strips.mp hz).2
  rw [he] at h
  exact Prod.ext he (spans_left (ho _) (hf _) h (mem_strips.mp hw).2 hx)

theorem strip_cover {a b x : ℝ} {i : α} (ha : a ∈ X) (hb : b ∈ X) (hi : i ∈ S)
    (hs : U i ⊆ Ioo a b) (ho : IsOpen (U i))
    (hf : ∀ x ∈ closure (U i), x ∉ U i → x ∈ X) (hx : x ∈ U i) :
    ∃ z ∈ strips S X U, z.1 = i ∧ x ∈ Ioo z.2.1 z.2.2 := by
  obtain ⟨p,hp,hm⟩ := run_cover ha hb hs ho hf hx
  rw [← spans_eq ho hf] at hp
  exact ⟨(i,p),mem_strips.mpr ⟨hi,hp⟩,rfl,hm⟩

end
end Lumii.PlaneCut.Wall
