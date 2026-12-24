import Lumii.PlaneCut.Ram.Generator.Env

/-!
Finite decision trees from local calculations.

An observation is the truth set of one machine expression. A path
decides every observation, but need not decide arbitrary predicates.
If each path admits one answer on some member of its filter, finitely
many numerical tests suffice on the entire input domain. The filter
extension in the proof never appears in an instruction.
-/

namespace Lumii.PlaneCut.Ram.Local
noncomputable section
open Generator Rewrite Set Filter

def truth (E : Env) (e : Expr E.n) := {x : E.Dom | e.yes (E.read x)}

variable {E : Env}

theorem truth_one (E : Env) : truth E .one = univ := by
  ext x; simp [truth,Expr.yes,Expr.val]

theorem truth_zero (E : Env) : truth E .zero = ∅ := by
  ext x; simp [truth,Expr.yes,Expr.val]

theorem truth_both (a b : Expr E.n) : truth E (a.both b) = truth E a ∩ truth E b := by
  ext x; simp [truth]

theorem truth_either (a b : Expr E.n) : truth E (a.either b) = truth E a ∪ truth E b := by
  ext x; simp [truth]

theorem truth_not (a : Expr E.n) : truth E (a.strict .one) = (truth E a)ᶜ := by
  ext x
  change (a.strict .one).yes (E.read x) ↔ ¬ 1 ≤ a.val (E.read x)
  rw [Expr.yes_strict,Expr.val,not_le]

structure Path (E : Env) where
  F : Filter E.Dom
  proper : F.NeBot
  decides : ∀ a : Expr E.n, truth E a ∈ F ∨ (truth E a)ᶜ ∈ F

attribute [instance] Path.proper

private def visible (E : Env) (U : Ultrafilter E.Dom) : Filter E.Dom where
  sets := {s | ∃ a : Expr E.n, truth E a ∈ U ∧ truth E a ⊆ s}
  univ_sets := ⟨.one,by rw [truth_one]; exact univ_mem,subset_univ _⟩
  sets_of_superset := by
    rintro _ _ ⟨a,ha,hs⟩ h
    exact ⟨a,ha,hs.trans h⟩
  inter_sets := by
    rintro _ _ ⟨a,ha,hs⟩ ⟨b,hb,ht⟩
    exact ⟨a.both b,by rw [truth_both]; exact inter_mem ha hb,
      by rw [truth_both]; exact inter_subset_inter hs ht⟩

private def observe (E : Env) (U : Ultrafilter E.Dom) : Path E where
  F := visible E U
  proper := by
    have h : (U : Filter E.Dom) ≤ visible E U := by
      rintro s ⟨_,ha,hs⟩
      exact mem_of_superset ha hs
    exact Filter.forall_mem_nonempty_iff_neBot.mp fun _ hs => nonempty_of_mem (h hs)
  decides := by
    intro a
    rcases U.mem_or_compl_mem (truth E a) with h|h
    · exact Or.inl ⟨a,h,Subset.rfl⟩
    · exact Or.inr ⟨a.strict .one,by rwa [truth_not],by rw [truth_not]⟩

structure Patches (E : Env) (P : Set E.Dom → Prop) : Prop where
  empty : P ∅
  shrink : ∀ {s t}, P s → t ⊆ s → P t
  split : ∀ (a : Expr E.n) (s : Set E.Dom),
    P (s ∩ truth E a) → P (s ∩ (truth E a)ᶜ) → P s

variable {P : Set E.Dom → Prop}

private def avoid (h : Patches E P) : Filter E.Dom where
  sets := {s | ∃ a : Expr E.n, P (truth E a) ∧ (truth E a)ᶜ ⊆ s}
  univ_sets := ⟨.zero,by rw [truth_zero]; exact h.empty,subset_univ _⟩
  sets_of_superset := by
    rintro _ _ ⟨a,ha,hs⟩ h'
    exact ⟨a,ha,hs.trans h'⟩
  inter_sets := by
    rintro _ _ ⟨a,ha,hs⟩ ⟨b,hb,ht⟩
    refine ⟨a.either b,?_,?_⟩
    · rw [truth_either]
      apply h.split a
      · exact h.shrink ha inter_subset_right
      · exact h.shrink hb fun _ hx => hx.1.resolve_left hx.2
    · rw [truth_either,compl_union]
      exact inter_subset_inter hs ht

theorem Patches.cover (h : Patches E P) (loc : ∀ p : Path E, ∃ s ∈ p.F, P s) :
    P univ := by
  by_contra hn
  have : (avoid h).NeBot := by
    constructor
    intro he
    have hm : (∅ : Set E.Dom) ∈ avoid h := by rw [he]; simp
    obtain ⟨a,ha,ht⟩ := hm
    exact hn (h.shrink ha (fun _ _ => Classical.byContradiction fun hx => ht hx))
  let U := Ultrafilter.of (avoid h)
  obtain ⟨s,⟨a,ha,hs⟩,hp⟩ := loc (observe E U)
  have hc : (truth E a)ᶜ ∈ avoid h := ⟨a,h.shrink hp hs,Subset.rfl⟩
  have hd : (truth E a)ᶜ ∈ (U : Filter E.Dom) := Ultrafilter.of_le _ hc
  have hbad : ∅ ∈ (U : Filter E.Dom) := by simpa using inter_mem ha hd
  exact empty_notMem _ hbad

def computes (E : Env) (y : E.Dom → Stacks) (s : Set E.Dom) :=
  ∃ t : Tree Unit E.n, ∀ x ∈ s, t.eval (E.read x) = ((),y x)

theorem computes_patches (E : Env) (y : E.Dom → Stacks) : Patches E (computes E y) where
  empty := ⟨.send () ⟨[],[],[],[]⟩,by simp⟩
  shrink := by
    rintro _ _ ⟨t,ht⟩ h
    exact ⟨t,fun x hx => ht x (h hx)⟩
  split := by
    rintro a s ⟨t,ht⟩ ⟨u,hu⟩
    refine ⟨.test a t u,fun x hx => ?_⟩
    rw [Tree.eval]
    split
    · rename_i h; exact ht x ⟨hx,h⟩
    · rename_i h; exact hu x ⟨hx,h⟩

theorem tree (E : Env) (y : E.Dom → Stacks)
    (h : ∀ p : Path E, ∃ out : Quad (Expr E.n),
      ∀ᶠ x in p.F, out.map (fun e => e.val (E.read x)) = y x) :
    ∃ t : Tree Unit E.n, ∀ x, t.eval (E.read x) = ((),y x) := by
  obtain ⟨t,ht⟩ := (computes_patches E y).cover (by
    intro p
    obtain ⟨out,ho⟩ := h p
    exact ⟨_,ho,.send () out,fun x hx => congrArg (fun w => ((),w)) hx⟩)
  exact ⟨t,fun x => ht x (mem_univ _)⟩

end
end Lumii.PlaneCut.Ram.Local
