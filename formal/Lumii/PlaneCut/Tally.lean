import Lumii.PlaneCut.Charges

/-!
Measure the finite-test traversal at the actual recursive calls. Each local
frame stays live while its children run in sequence.
-/

open Lumii.SphereChart Lumii.PlanarCandidates

namespace Lumii.PlaneCut.Trapezoid
noncomputable section
open scoped Classical

structure Tally where
  answer : Answer
  totalWork : ℝ
  peakFrame : ℝ

/-- In the child loop, `peakFrame` holds the maximum of the children already
visited (and zero), excluding the parent frame. -/
def Tally.addChild (r child : Tally) : Tally :=
  ⟨child.answer, r.totalWork + child.totalWork, max child.peakFrame r.peakFrame⟩

def runTally (B : Builder Trapezoid) (inside outside : Weight)
    (work frame : Cursor Trapezoid → ℝ) : ℕ → Cursor Trapezoid → ℝ → Answer → Tally
  | 0, a, b, acc =>
    let ans := (Listing.enumerate (leafPoints a.active a.id.band.region)).foldl
      (fun r x => best r (x, b + realScore a.active inside outside x)) acc
    ⟨ans, work a, frame a⟩
  | n+1, a, b, acc =>
    let d := a.bound / B.ρ
    if (a.active.card : ℝ) ≤ d then
      let child := runTally B inside outside work frame n { a with bound := d } b acc
      ⟨child.answer, work a + child.totalWork, frame a + max child.peakFrame 0⟩
    else
      let H := a.id.choose (B.compress a.id a.active) B.ρ B.j
      let acc' := (B.features H a.id).foldl
        (fun r f => best r (f.search a.active inside outside b)) acc
      let children : Tally := (B.pieces H a.id).foldl (fun r u =>
        let next := u.scan a.active inside outside
        r.addChild (runTally B inside outside work frame n ⟨u, next.1, d⟩
          (b + next.2) r.answer)) ⟨acc', work a, 0⟩
      { children with peakFrame := frame a + children.peakFrame }

private theorem foldr_max_init {α : Type*} (L : List α) (reserve : α → ℝ) (x y : ℝ) :
    L.foldr (fun c z => max (reserve c) z) (max x y) =
      max x (L.foldr (fun c z => max (reserve c) z) y) := by
  induction L with
  | nil => rfl
  | cons c L ih => simp only [List.foldr_cons, ih, max_left_comm (reserve c) x]

private theorem fold_tally {α : Type*} (L : List α) (child : Answer → α → Tally)
    (step : Answer → α → Answer) (cost reserve : α → ℝ)
    (h : ∀ c ∈ L, ∀ r, child r c = ⟨step r c, cost c, reserve c⟩) (init : Tally) :
    L.foldl (fun r c => r.addChild (child r.answer c)) init =
      ⟨L.foldl step init.answer, init.totalWork + (L.map cost).sum,
        L.foldr (fun c z => max (reserve c) z) init.peakFrame⟩ := by
  induction L generalizing init with
  | nil => simp
  | cons c L ih =>
    simp only [List.foldl_cons, h c (by simp)]
    rw [ih (fun u hu => h u (List.mem_cons_of_mem _ hu))]
    simp only [Tally.addChild, List.map_cons, List.sum_cons, List.foldr_cons, add_assoc,
      foldr_max_init]

variable {B : Builder Trapezoid} {S : Finset Key}

/-- The measured execution returns the unmeasured answer and realizes both
plan recurrences, with no sign restriction on the local charges. -/
theorem runTally_eq (hb : Builds B) (hg : UsesBands B) (hp : Positive S)
    (inside outside : Weight) (work frame : Cursor Trapezoid → ℝ)
    {l n : ℕ} {a : Cursor Trapezoid} (ha : B.Record S l a) (b : ℝ) (acc : Answer) :
    runTally B inside outside work frame n a b acc =
      ⟨run B inside outside n a b acc, B.plan.dfsWork work n a, B.plan.peak frame n a⟩ := by
  induction n generalizing l a b acc with
  | zero => rfl
  | succ n ih =>
    rw [runTally, run, Plan.dfsWork, Plan.peak]
    dsimp only
    split
    · rename_i h
      have he : B.sample a = ∅ := by rw [Builder.sample, ite_eq_left h]
      have own : conflicts a.active (B.cell a.id) = a.active := by
        rw [ha.active, conflicts_nested (Set.Subset.refl _)]
      have hdesc : B.descend a a.id = { a with bound := a.bound / B.ρ } := by
        simp only [Builder.descend, own]
      have ha' : B.Record S (l+1) { a with bound := a.bound / B.ρ } :=
        ⟨ha.active, by simp only [ha.bound, pow_succ, div_div]⟩
      simp only [Builder.plan, he, (hb.carry a.id).2, List.map_cons,
        List.map_nil, List.sum_cons, List.sum_nil, add_zero, List.foldr_cons,
        List.foldr_nil, hdesc, ih ha']
    · rename_i h
      have he : a.id.choose (B.compress a.id a.active) B.ρ B.j = B.sample a := by
        rw [Builder.sample, ite_eq_right h, choose, finiteMeet_eq, Sketch.choose, hg.region]
      have sp := (Builder.step hb hp ha).1
      have hact : Positive a.active := fun k hk =>
        hp k (conflicts_subset (ha.active ▸ hk : k ∈ conflicts S (B.cell a.id)))
      let L := B.pieces (B.sample a) a.id
      let child (r : Answer) (u : Trapezoid) :=
        let next := u.scan a.active inside outside
        runTally B inside outside work frame n ⟨u, next.1, a.bound / B.ρ⟩ (b + next.2) r
      let step (r : Answer) (u : Trapezoid) :=
        let next := u.scan a.active inside outside
        run B inside outside n ⟨u, next.1, a.bound / B.ρ⟩ (b + next.2) r
      let cost (u : Trapezoid) := B.plan.dfsWork work n (B.descend a u)
      let reserve (u : Trapezoid) := B.plan.peak frame n (B.descend a u)
      have hchild : ∀ u ∈ L, ∀ r, child r u = ⟨step r u, cost u, reserve u⟩ := by
        intro u hu r
        have hc : B.descend a u ∈ B.plan.children a := List.mem_map_of_mem hu
        have hc' : B.Record S (l+1) (B.descend a u) := by
          constructor
          · change conflicts a.active (B.cell u) = _
            rw [ha.active]
            exact conflicts_nested (sp.sub hc)
          · simp only [Builder.descend, ha.bound, pow_succ, div_div]
        dsimp only [child, step, cost, reserve]
        rw [scan_eq u _ _ _ hact, ← hg.region u, ← hg.probe u]
        exact ih hc' _ _
      simp only [he, Builder.plan, List.map_map, List.foldr_map, Function.comp_def]
      let afterCuts := (B.features (B.sample a) a.id).foldl
        (fun r f => best r (f.search a.active inside outside b)) acc
      change { L.foldl (fun (r : Tally) u => r.addChild (child r.answer u)) ⟨afterCuts, work a, 0⟩
          with peakFrame := frame a + (L.foldl
            (fun (r : Tally) u => r.addChild (child r.answer u)) ⟨afterCuts, work a, 0⟩).peakFrame } =
        ⟨L.foldl step afterCuts, work a + (L.map cost).sum,
          frame a + L.foldr (fun u z => max (reserve u) z) 0⟩
      rw [fold_tally L child step cost reserve hchild]

end
end Lumii.PlaneCut.Trapezoid
