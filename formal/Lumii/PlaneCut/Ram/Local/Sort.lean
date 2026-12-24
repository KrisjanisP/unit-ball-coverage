import Lumii.PlaneCut.Ram.Local.Data
import Lumii.PlaneCut.Wall.Rank

namespace Lumii.PlaneCut.Ram.Local
noncomputable section
open Generator Filter Wall

variable {E : Env} {p : Path E} {α : Type} {P : (E.Dom → α) → Prop}
  {S : E.Dom → Finset α}

theorem Bunch.sorted (h : Bunch p P S) (o : LinearOrder α)
    (test : ∀ ⦃a b⦄, P a → P b → Settled p (fun x => o.le (a x) (b x)))
    (L : E.Dom → List α)
    (hL : ∀ x, (L x).Nodup ∧ (L x).Pairwise o.le ∧ ∀ z, z ∈ L x ↔ z ∈ S x) :
    Series p P L := by
  classical
  let : LinearOrder α := o
  obtain ⟨_, ⟨fs, hP, hfs⟩, hmem⟩ := h
  have hrep : ∀ᶠ x in p.F, ∀ z, z ∈ S x ↔ z ∈ fs.map (fun f => f x) := by
    filter_upwards [hmem, hfs] with x hx hxe
    simpa only [hxe] using hx
  let q (a b : E.Dom → α) : Prop := ∀ᶠ x in p.F, a x ≤ b x
  -- Settle the finite comparison table before choosing a reference point.
  have hcmp : ∀ᶠ x in p.F, ∀ a ∈ fs, ∀ b ∈ fs, a x ≤ b x ↔ q a b := by
    apply (fs.finite_toSet.eventually_all).2
    intro a ha
    apply (fs.finite_toSet.eventually_all).2
    intro b hb
    by_cases hab : q a b
    · exact hab.mono fun _ hx => iff_of_true hx hab
    · have hnot : ∀ᶠ x in p.F, ¬ a x ≤ b x :=
        Or.resolve_left (test (hP a ha) (hP b hb)) hab
      exact hnot.mono fun _ hx => iff_of_false hx hab
  obtain ⟨y, hy, hyc⟩ := (hrep.and hcmp).exists
  have lift (l : List α) (hl : l ⊆ fs.map (fun f => f y)) :
      ∃ gs : List (E.Dom → α), gs ⊆ fs ∧ gs.map (fun f => f y) = l := by
    induction l with
    | nil => exact ⟨[], by simp, rfl⟩
    | cons z zs ih =>
      obtain ⟨a, ha, hza⟩ := List.mem_map.mp (hl (List.mem_cons_self ..))
      obtain ⟨gs, hgs, hgsy⟩ := ih (fun _ hz => hl (List.mem_cons_of_mem _ hz))
      exact ⟨a :: gs, List.cons_subset.mpr ⟨ha, hgs⟩,
        by simp only [List.map_cons, hza, hgsy]⟩
  obtain ⟨gs, hgs, hgy⟩ := lift (L y) fun z hz => (hy z).mp (((hL y).2.2 z).mp hz)
  have strict (u : E.Dom) : (L u).Pairwise (· < ·) :=
    (hL u).2.1.imp₂ (fun _ _ hle hne => lt_of_le_of_ne hle hne) (hL u).1
  have hgsy : (gs.map (fun f => f y)).Pairwise (· < ·) := hgy.symm ▸ strict y
  refine ⟨gs, fun a ha => hP a (hgs ha), ?_⟩
  filter_upwards [hrep, hcmp] with x hx hxc
  have compare (a : E.Dom → α) (ha : a ∈ fs) (b : E.Dom → α) (hb : b ∈ fs) :
      a x ≤ b x ↔ a y ≤ b y :=
    (hxc a ha b hb).trans (hyc a ha b hb).symm
  have eq (a : E.Dom → α) (ha : a ∈ fs) (b : E.Dom → α) (hb : b ∈ fs) :
      a x = b x ↔ a y = b y := by
    simp only [le_antisymm_iff, compare a ha b hb, compare b hb a ha]
  have hgsx : (gs.map (fun f => f x)).Pairwise (· < ·) := by
    apply List.pairwise_map.mpr
    apply (List.pairwise_map.mp hgsy).imp_of_mem
    intro a b ha hb hab
    simpa only [lt_iff_le_not_ge, compare a (hgs ha) b (hgs hb),
      compare b (hgs hb) a (hgs ha)] using hab
  refine (strict x).eq_of_mem_iff hgsx fun z => ?_
  rw [(hL x).2.2 z, hx z]
  constructor
  · intro hz
    obtain ⟨a, ha, hza⟩ := List.mem_map.mp hz
    have hay : a y ∈ L y :=
      ((hL y).2.2 _).mpr ((hy _).mpr (List.mem_map.mpr ⟨a, ha, rfl⟩))
    rw [← hgy] at hay
    obtain ⟨b, hb, hyb⟩ := List.mem_map.mp hay
    exact List.mem_map.mpr ⟨b, hb, ((eq b (hgs hb) a ha).mpr hyb).trans hza⟩
  · intro hz
    obtain ⟨b, hb, hzb⟩ := List.mem_map.mp hz
    exact List.mem_map.mpr ⟨b, hgs hb, hzb⟩

theorem Bunch.records [r : Rank α] (h : Bunch p P S)
    (test : ∀ ⦃a b⦄, P a → P b → Settled p (fun x => r.order.le (a x) (b x))) :
    Series p P (fun x => (Listing.enumerate (S x).attach).map Subtype.val) := by
  refine h.sorted r.order test _ fun x => ⟨?_, ?_, ?_⟩
  · exact (Listing.nodup _).map Subtype.val_injective
  · exact List.pairwise_map.mpr (Wall.record_order (S x))
  · intro z
    constructor
    · intro hz
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp hz
      exact a.property
    · intro hz
      exact List.mem_map.mpr ⟨⟨z, hz⟩, Listing.mem.mpr (Finset.mem_attach _ _), rfl⟩

end
end Lumii.PlaneCut.Ram.Local
