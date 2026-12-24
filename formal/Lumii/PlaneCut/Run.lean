import Lumii.PlaneCut.Builder
import Lumii.PlaneCut.ConflictTest

/-!
Use the finite geometry tests in the traversal. A cursor now holds the
only copy of the active list. There is no global conflict test on descent:
the child filter uses at most eleven points per remaining key and a probe.
A carry changes only the threshold. Compression and the stopped drawing
are still inputs to this mathematical algorithm.
-/

open Lumii.SphereChart Lumii.PlanarCandidates

namespace Lumii.PlaneCut
noncomputable section
open scoped Classical

def finiteMeet (T : Set Plane) (k l : Key) : Prop :=
  k ≠ l ∧ ∃ x ∈ pairPoints k l, x ∈ T

theorem finiteMeet_eq (T : Set Plane) : finiteMeet T = meet T := by
  funext k l
  apply propext
  constructor
  · rintro ⟨hn, x, hx, ht⟩
    exact ⟨hn, x, ht, on_of_mem_pairPoints hx⟩
  · rintro ⟨hn, x, ht, hx⟩
    exact ⟨hn, x, (mem_pairPoints_iff hn).mpr hx, ht⟩

namespace Trapezoid

def scan (c : Trapezoid) (F : Finset Key) (inside outside : Weight) : Finset Key × ℝ :=
  (F.filter c.reaches,
    realScore (F.filter (fun k => ¬c.reaches k)) inside outside c.band.probe)

theorem scan_eq (c : Trapezoid) (F : Finset Key) (inside outside : Weight)
    (hp : Positive F) :
    c.scan F inside outside =
      (conflicts F c.band.region,
        realScore (F \ conflicts F c.band.region) inside outside c.band.probe) := by
  have eq : F.filter c.reaches = conflicts F c.band.region := by
    ext k
    rw [Finset.mem_filter]
    exact ⟨fun h => (c.reaches_iff h.1 (hp k h.1)).mp h.2, fun h =>
      ⟨conflicts_subset h, (c.reaches_iff (conflicts_subset h) (hp k (conflicts_subset h))).mpr h⟩⟩
  unfold scan
  rw [Finset.filter_not, eq]

def choose (c : Trapezoid) (A : Sketch) (ρ j : ℕ) : Finset Key :=
  if h : A.pool.Nonempty then
    (Sample.draws A.pool h A.weight (finiteMeet c.band.region) (A.heavy ρ) (4*ρ*j)).toFinset
  else ∅

def run (B : Builder Trapezoid) (inside outside : Weight) :
    ℕ → Cursor Trapezoid → ℝ → Answer → Answer
  | 0, a, b, acc =>
    (Listing.enumerate (leafPoints a.active a.id.band.region)).foldl
      (fun r x => best r (x, b + realScore a.active inside outside x)) acc
  | n+1, a, b, acc =>
    let d := a.bound / B.ρ
    if (a.active.card : ℝ) ≤ d then run B inside outside n { a with bound := d } b acc
    else
      let H := a.id.choose (B.compress a.id a.active) B.ρ B.j
      let acc' := (B.features H a.id).foldl
        (fun r f => best r (f.search a.active inside outside b)) acc
      (B.pieces H a.id).foldl (fun r u =>
        let next := u.scan a.active inside outside
        run B inside outside n ⟨u, next.1, d⟩ (b + next.2) r) acc'

def solve (B : Builder Trapezoid) (S : Finset Key) (inside outside : Weight) : Answer :=
  if S = ∅ then (0, 0) else
    run B inside outside (Nat.log B.ρ S.card) (B.start S) 0
      (point (boxRadius S) (boxRadius S), ∑ k ∈ S, outside k)

structure UsesBands (B : Builder Trapezoid) : Prop where
  region : ∀ c, B.cell c = c.band.region
  probe : ∀ c, B.probe c = c.band.probe

variable {B : Builder Trapezoid} {S : Finset Key}

private theorem fold_same {α : Type*} (L : List α) (f g : Answer → α → Answer)
    (h : ∀ c ∈ L, ∀ r, f r c = g r c) (init : Answer) :
    L.foldl f init = L.foldl g init := by
  induction L generalizing init with
  | nil => rfl
  | cons c L ih =>
    rw [List.foldl_cons, List.foldl_cons, h c (by simp)]
    exact ih (fun x hx => h _ (List.mem_cons_of_mem _ hx)) _

theorem run_eq_visit (hb : Builds B) (hg : UsesBands B) (hp : Positive S)
    (inside outside : Weight) {l n : ℕ} {a : Cursor Trapezoid} (ha : B.Record S l a)
    (b : ℝ) (acc : Answer) :
    run B inside outside n a b acc =
      visit B.plan inside outside n a a.active b acc := by
  induction n generalizing l a b acc with
  | zero => simp only [run, visit, Builder.plan, hg.region]
  | succ n ih =>
    have sp := (Builder.step hb hp ha).1
    have hact : Positive a.active := fun k hk =>
      hp k (conflicts_subset (ha.active ▸ hk : k ∈ conflicts S (B.cell a.id)))
    have own : conflicts a.active (B.cell a.id) = a.active := by
      rw [ha.active, conflicts_nested (Set.Subset.refl _)]
    rw [run, visit]
    dsimp only
    split
    · rename_i h
      have he : B.sample a = ∅ := by rw [Builder.sample, ite_eq_left h]
      have carry := hb.carry a.id
      have ha' : B.Record S (l+1) { a with bound := a.bound / B.ρ } :=
        ⟨ha.active, by simp only [ha.bound, pow_succ, div_div]⟩
      rw [ih ha']
      simp only [Builder.plan, he, carry.1, carry.2, List.map_cons, List.map_nil,
        List.foldl_cons, List.foldl_nil, Builder.descend, own, Finset.sdiff_self]
      simp [realScore]
    · rename_i h
      have he : a.id.choose (B.compress a.id a.active) B.ρ B.j = B.sample a := by
        rw [Builder.sample, ite_eq_right h, choose, finiteMeet_eq, Sketch.choose, hg.region]
      rw [he]
      change _ = ((B.pieces (B.sample a) a.id).map (B.descend a)).foldl _ _
      rw [List.foldl_map]
      apply fold_same
      intro u hu r
      have hc : B.descend a u ∈ B.plan.children a := List.mem_map_of_mem hu
      have sub := sp.sub hc
      have hc' : B.Record S (l+1) (B.descend a u) := by
        constructor
        · change conflicts a.active (B.cell u) = _
          rw [ha.active]
          exact conflicts_nested sub
        · simp only [Builder.descend, ha.bound, pow_succ, div_div]
      rw [scan_eq u _ _ _ hact, ← hg.region u, ← hg.probe u]
      exact ih hc' _ _

theorem solve_spec (hb : Builds B) (hg : UsesBands B) (hp : Positive S)
    (inside outside : Weight) (hn : ∀ k ∈ S, 0 ≤ inside k ∧ 0 ≤ outside k) :
    let r := solve B S inside outside
    r.2 = realScore S inside outside r.1 ∧ ∀ x, realScore S inside outside x ≤ r.2 := by
  have eq : solve B S inside outside = B.solve S inside outside := by
    unfold solve Builder.solve
    split
    · rfl
    · exact run_eq_visit hb hg hp inside outside (Builder.start_record hb.toDraws hp) _ _
  rw [eq]
  exact Builder.solve_spec hb hp inside outside hn

end Trapezoid
end
end Lumii.PlaneCut
