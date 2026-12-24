import Lumii.PlaneCut.Ram.Local.Data

namespace Lumii.PlaneCut.Ram.Local
noncomputable section
open Generator Filter
open scoped Classical

variable {E : Env} {p : Path E} {α β : Type*}
  {P : (E.Dom → α) → Prop} {Q : (E.Dom → β) → Prop}
  {S T : E.Dom → Finset α} {U : E.Dom → Finset β} {a : E.Dom → α}

private theorem bunch_iff_representatives :
    Bunch p P S ↔
      ∃ fs : List (E.Dom → α), (∀ f ∈ fs, P f) ∧
        ∀ᶠ x in p.F, ∀ z, z ∈ S x ↔ z ∈ fs.map (fun f => f x) := by
  constructor
  · rintro ⟨L, ⟨fs, hfs, efs⟩, eL⟩
    exact ⟨fs, hfs, by
      filter_upwards [efs, eL] with x hx hy
      simpa only [hx] using hy⟩
  · rintro ⟨fs, hfs, e⟩
    exact ⟨_, ⟨fs, hfs, Eventually.of_forall fun _ => rfl⟩, e⟩

theorem Bunch.congr (h : Bunch p P S) (e : ∀ᶠ x in p.F, S x = T x) : Bunch p P T := by
  obtain ⟨L, hL, hmem⟩ := h
  exact ⟨L, hL, by
    filter_upwards [hmem, e] with x hx he
    simpa only [← he] using hx⟩

theorem Bunch.empty (p : Path E) (P : (E.Dom → α) → Prop) : Bunch p P (fun _ => ∅) := by
  exact bunch_iff_representatives.mpr ⟨[], by simp, Eventually.of_forall fun _ => by simp⟩

theorem Bunch.singleton (ha : P a) : Bunch p P (fun x => {a x}) := by
  exact bunch_iff_representatives.mpr ⟨[a], by simpa using ha, Eventually.of_forall fun _ => by simp⟩

theorem Bunch.insert [DecidableEq α] (h : Bunch p P S) (ha : P a) :
    Bunch p P (fun x => Insert.insert (a x) (S x)) := by
  obtain ⟨fs, hfs, e⟩ := bunch_iff_representatives.mp h
  refine bunch_iff_representatives.mpr ⟨a :: fs, ?_, ?_⟩
  · intro f hf
    rcases List.mem_cons.mp hf with rfl | hf
    · exact ha
    · exact hfs f hf
  · filter_upwards [e] with x hx z
    simp only [Finset.mem_insert, List.map_cons, List.mem_cons, hx z]

/-- Induction on representatives, allowing eventual equality of the represented finsets. -/
theorem Bunch.induction [DecidableEq α] (h : Bunch p P S) {C : (E.Dom → Finset α) → Prop}
    (hcongr : ∀ {V W}, C V → (∀ᶠ x in p.F, V x = W x) → C W)
    (hempty : C (fun _ => ∅))
    (hinsert : ∀ {a V}, P a → C V → C (fun x => Insert.insert (a x) (V x))) : C S := by
  obtain ⟨fs, hfs, e⟩ := bunch_iff_representatives.mp h
  have go : ∀ ls : List (E.Dom → α), (∀ f ∈ ls, P f) →
      C (fun x => (ls.map (fun f => f x)).toFinset) := by
    intro ls
    induction ls with
    | nil =>
      intro _
      simpa only [List.map_nil, List.toFinset_nil] using hempty
    | cons f ls ih =>
      intro hs
      have hhead : P f := hs f List.mem_cons_self
      have htail : ∀ g ∈ ls, P g := fun g hg => hs g (List.mem_cons_of_mem _ hg)
      simpa only [List.map_cons, List.toFinset_cons] using hinsert hhead (ih htail)
  exact hcongr (go fs hfs) (e.mono fun _ hx =>
    Finset.ext fun z => List.mem_toFinset.trans (hx z).symm)

theorem Bunch.union [DecidableEq α] (h : Bunch p P S) (g : Bunch p P T) :
    Bunch p P (fun x => S x ∪ T x) := by
  refine h.induction (C := fun V => Bunch p P (fun x => V x ∪ T x)) ?_ ?_ ?_
  · intro V W hV e
    exact hV.congr (e.mono fun x hx => by rw [hx])
  · simpa only [Finset.empty_union] using g
  · intro a V ha ih
    simpa only [Finset.insert_union] using ih.insert ha

theorem Bunch.image [DecidableEq β] (h : Bunch p P S) (f : E.Dom → α → β)
    (hf : ∀ a, P a → Q (fun x => f x (a x))) :
    Bunch p Q (fun x => (S x).image (f x)) := by
  refine h.induction (C := fun V => Bunch p Q (fun x => (V x).image (f x))) ?_ ?_ ?_
  · intro V W hV e
    exact hV.congr (e.mono fun x hx => by rw [hx])
  · simpa only [Finset.image_empty] using Bunch.empty p Q
  · intro a V ha ih
    simpa only [Finset.image_insert] using ih.insert (hf a ha)

theorem Bunch.biUnion [DecidableEq β] (h : Bunch p P S) (f : E.Dom → α → Finset β)
    (hf : ∀ a, P a → Bunch p Q (fun x => f x (a x))) :
    Bunch p Q (fun x => (S x).biUnion (f x)) := by
  refine h.induction (C := fun V => Bunch p Q (fun x => (V x).biUnion (f x))) ?_ ?_ ?_
  · intro V W hV e
    exact hV.congr (e.mono fun x hx => by rw [hx])
  · simpa only [Finset.biUnion_empty] using Bunch.empty p Q
  · intro a V ha ih
    simpa only [Finset.biUnion_insert] using (hf a ha).union ih

theorem Bunch.product (h : Bunch p P S) (g : Bunch p Q U) :
    Bunch p (Both P Q) (fun x => S x ×ˢ U x) := by
  have hp := h.biUnion (Q := Both P Q) (fun x z => (U x).image (fun y => (z, y)))
    (fun a ha => g.image (fun x y => (a x, y)) (fun b hb => ⟨ha, hb⟩))
  refine hp.congr (Eventually.of_forall fun x => ?_)
  ext ⟨z, y⟩
  simp only [Finset.mem_biUnion, Finset.mem_image, Prod.mk.injEq, Finset.mem_product]
  constructor
  · rintro ⟨a, ha, b, hb, rfl, rfl⟩
    exact ⟨ha, hb⟩
  · rintro ⟨hz, hy⟩
    exact ⟨z, hz, y, hy, rfl, rfl⟩

theorem Bunch.filter (h : Bunch p P S) (r : E.Dom → α → Prop) [∀ x, DecidablePred (r x)]
    (hr : ∀ a, P a → Settled p (fun x => r x (a x))) :
    Bunch p P (fun x => (S x).filter (r x)) := by
  refine h.induction (C := fun V => Bunch p P (fun x => (V x).filter (r x))) ?_ ?_ ?_
  · intro V W hV e
    exact hV.congr (e.mono fun x hx => by rw [hx])
  · simpa only [Finset.filter_empty] using Bunch.empty p P
  · intro a V ha ih
    rcases hr a ha with yes | no
    · exact (ih.insert ha).congr (yes.mono fun _ hx => by
        simp only [Finset.filter_insert, ite_eq_left hx])
    · exact ih.congr (no.mono fun _ hx => by simp only [Finset.filter_insert, ite_eq_right hx])

theorem Bunch.all (h : Bunch p P S) (r : E.Dom → α → Prop)
    (hr : ∀ a, P a → Settled p (fun x => r x (a x))) :
    Settled p (fun x => ∀ z ∈ S x, r x z) := by
  refine h.induction (C := fun V => Settled p (fun x => ∀ z ∈ V x, r x z)) ?_ ?_ ?_
  · intro V W hV e
    exact hV.congr (e.mono fun x hx => by rw [hx])
  · exact Or.inl (Eventually.of_forall fun _ => by simp)
  · intro a V ha ih
    exact ((hr a ha).and ih).congr (Eventually.of_forall fun _ => (Finset.forall_mem_insert ..).symm)

theorem Bunch.ex (h : Bunch p P S) (r : E.Dom → α → Prop)
    (hr : ∀ a, P a → Settled p (fun x => r x (a x))) :
    Settled p (fun x => ∃ z ∈ S x, r x z) := by
  refine h.induction (C := fun V => Settled p (fun x => ∃ z ∈ V x, r x z)) ?_ ?_ ?_
  · intro V W hV e
    exact hV.congr (e.mono fun x hx => by rw [hx])
  · exact Or.inr (Eventually.of_forall fun _ => by simp)
  · intro a V ha ih
    exact ((hr a ha).or ih).congr (Eventually.of_forall fun _ => (Finset.exists_mem_insert ..).symm)

theorem Bunch.mem (h : Bunch p P S) (he : Same p P) (ha : P a) :
    Settled p (fun x => a x ∈ S x) := by
  exact (h.ex (fun x z => z = a x) (fun _ hb => he hb ha)).congr
    (Eventually.of_forall fun _ => by simp)

theorem Bunch.isEmpty (h : Bunch p P S) : Settled p (fun x => S x = ∅) :=
  (h.all (fun _ _ => False) (fun _ _ => Settled.const p False)).congr
    (Eventually.of_forall fun _ => Finset.eq_empty_iff_forall_notMem.symm)

end
end Lumii.PlaneCut.Ram.Local
