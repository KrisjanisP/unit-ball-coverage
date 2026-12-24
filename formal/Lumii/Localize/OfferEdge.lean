import Lumii.WeightPlan
import Lumii.ScoreBound.Ordered

/-! Every feature offer has its true score, and every pair contact is offered. -/

namespace Lumii.Localize.Profile

open Lumii.SphereChart Lumii.PlaneCut Lumii.PlanarCandidates Lumii.WeightScript Lumii.ScoreBound

def Contact (S : Finset Key) (x : Plane) : Prop :=
  ∃ k ∈ S, ∃ l ∈ S, k ≠ l ∧ ‖x - k.1‖ ^ 2 = k.2 ∧ ‖x - l.1‖ ^ 2 = l.2

def Accounts {X : Type} (tag : Plane → X) (A : Set Plane) (S : Finset Key)
    (f : Plane → ℝ) (L : List (X × ℝ)) : Prop :=
  (∀ u ∈ L, ∃ x ∈ A, u = (tag x, f x)) ∧ ∀ x ∈ A, Contact S x → (tag x, f x) ∈ L

open private Sweep.Window Sweep.Window.mk Sweep.Window.tail Sweep.Window.limits Sweep.Window.bounds
  Sweep.update_eq Sweep.head_buckets Sweep.mid_mem from Lumii.PlaneCut.Sweep

private theorem sweep_offers {X : Type} (tag : Plane → X) (e : Edge) (S : Finset Key)
    (w v : Weight) (b : ℝ) {a x : ℝ} {ts : List ℝ}
    (win : Sweep.Window S e.contacts e.lo e.hi a ts) (hx : x ∈ Set.Ioo a (ts.headD e.hi)) :
    let L := offers (sweep (tag ∘ e.path) e (Sweep.buckets S e.contacts ts) x)
      (pack w v) (Sweep.score S (e.values w v) b x)
    (∀ u ∈ L, ∃ t ∈ Set.Ioo a e.hi, u = (tag (e.path t), Sweep.score S (e.values w v) b t)) ∧
      ∀ t ∈ x :: ts, (tag (e.path t), Sweep.score S (e.values w v) b t) ∈ L := by
  induction ts generalizing a x with
  | nil =>
    simp only [Sweep.buckets, List.map_nil, sweep, offers, Function.comp_apply, List.mem_singleton]
    exact ⟨fun _ h => ⟨x, hx, h⟩, by rintro _ rfl; rfl⟩
  | cons t ts ih =>
    change x ∈ Set.Ioo a t at hx
    have ht := Sweep.Window.bounds win t (by simp)
    have tail := Sweep.Window.tail win
    have hlim := Sweep.Window.limits tail
    let y := Sweep.mid t (ts.headD e.hi)
    have hy : y ∈ Set.Ioo t (ts.headD e.hi) := Sweep.mid_mem hlim.1
    have atEvent := Sweep.update_eq (e.stable S w v) b win hx (y := t) ⟨ht.1, hlim.1⟩
    have after := Sweep.update_eq (e.stable S w v) b win hx (y := y) ⟨ht.1.trans hy.1, hy.2⟩
    unfold y at after
    obtain ⟨sound, cover⟩ := ih tail hy
    rw [show Sweep.buckets S e.contacts (t :: ts) =
      (t, Sweep.tied S e.contacts t) :: Sweep.buckets S e.contacts ts from rfl,
      sweep, Sweep.head_buckets]
    simp only [offers, delta_eval, atEvent, after, List.singleton_append, Function.comp_apply]
    constructor
    · intro u hu
      rcases List.mem_cons.mp hu with rfl | hu
      · exact ⟨x, ⟨hx.1, hx.2.trans ht.2⟩, rfl⟩
      rcases List.mem_cons.mp hu with rfl | hu
      · exact ⟨t, ht, rfl⟩
      obtain ⟨z, hz, he⟩ := sound u hu
      exact ⟨z, ⟨ht.1.trans hz.1, hz.2⟩, he⟩
    · intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact List.mem_cons_self
      apply List.mem_cons_of_mem
      rcases List.mem_cons.mp hz with rfl | hz
      · exact List.mem_cons_self
      exact List.mem_cons_of_mem _ (cover z (List.mem_cons_of_mem _ hz))

/-- If both rims support the entire edge, its continuous image lies in a
finite set. This case need not produce any events. -/
private theorem contact_event_or_singleton (e : Edge) (S : Finset Key) {t : ℝ}
    (ht : t ∈ Set.Ioo e.lo e.hi) (h : Contact S (e.path t)) :
    t ∈ S.biUnion e.contacts ∨ e.region.Subsingleton := by
  obtain ⟨k, hk, l, hl, hne, hkt, hlt⟩ := h
  rcases e.complete k with sk | hit
  · rcases e.complete l with sl | hit
    · have hsub : e.region ⊆ ↑(pairPoints k l) := by
        rintro _ ⟨u, hu, rfl⟩
        exact mem_pairPoints_of_on hne (sk u hu) (sl u hu)
      have hc : IsPreconnected e.region := isPreconnected_Ioo.image e.path e.cont
      exact Or.inr (hc.isDiscrete_iff_subsingleton.mp
        ((pairPoints k l).finite_toSet.subset hsub).isDiscrete)
    · exact Or.inl (Finset.mem_biUnion.mpr ⟨l, hl, hit t ht hlt⟩)
  · exact Or.inl (Finset.mem_biUnion.mpr ⟨k, hk, hit t ht hkt⟩)

theorem feature_accounts {X : Type} (tag : Plane → X) (S : Finset Key) (w v : Weight)
    (b : ℝ) (a : Feature) :
    Accounts tag a.region S (fun x => b + realScore S w v x)
      (offers (feature tag S a) (pack w v) b) := by
  cases a with
  | vertex x => simp [Accounts, Feature.region, feature, offers, pointExpr_eval]
  | edge e =>
    obtain ⟨ts, hs, hm, he⟩ := Sweep.sortedGroups_spec S e.contacts
    change Sweep.sortedGroups S e.contacts = Sweep.buckets S e.contacts ts at he
    have win : Sweep.Window S e.contacts e.lo e.hi e.lo ts := by
      refine Sweep.Window.mk le_rfl e.proper ?_ hs fun k hk t ht _ =>
        (hm t).mpr (Finset.mem_biUnion.mpr ⟨k, hk, ht⟩)
      intro t ht
      obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp ((hm t).mp ht)
      exact e.interior k t hk
    let x := Sweep.mid e.lo (ts.headD e.hi)
    have hx : x ∈ Set.Ioo e.lo (ts.headD e.hi) := Sweep.mid_mem (Sweep.Window.limits win).1
    obtain ⟨sound, cover⟩ := sweep_offers tag e S w v b win hx
    simp only [Feature.region, feature, he, Sweep.head_buckets, offers, pointExpr_eval]
    constructor
    · intro u hu
      obtain ⟨t, ht, heq⟩ := sound u hu
      exact ⟨e.path t, Set.mem_image_of_mem _ ht, heq⟩
    · rintro _ ⟨t, ht, rfl⟩ h
      rcases contact_event_or_singleton e S ht h with hit | single
      · exact cover t (List.mem_cons_of_mem _ ((hm t).mpr hit))
      · have hx' : x ∈ Set.Ioo e.lo e.hi := ⟨hx.1, hx.2.trans_le (Sweep.Window.limits win).2⟩
        rw [single (Set.mem_image_of_mem e.path ht) (Set.mem_image_of_mem e.path hx')]
        exact cover x List.mem_cons_self

end Lumii.Localize.Profile
