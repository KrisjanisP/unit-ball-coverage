import Lumii.PlaneCut.Weighted.Leaf

open Lumii.SphereChart

namespace Lumii.PlaneCut.Ram.Leaf
noncomputable section
open Input Direct

def Wins (S : Finset Plane) (pay : Plane → ℝ) (r : Answer) (x : Plane) :=
  x ∈ S ∧ r.2 < pay x ∧ ∀ y ∈ S, pay y < pay x ∨
    (pay y = pay x ∧ Listing.pointTuple x ≤ Listing.pointTuple y)

private theorem wins_unique {S : Finset Plane} {pay : Plane → ℝ} {r : Answer}
    {x y : Plane} (hx : Wins S pay r x) (hy : Wins S pay r y) : x = y := by
  have hxy := hx.2.2 y hy.1
  have hyx := hy.2.2 x hx.1
  have hle : pay x ≤ pay y := hyx.elim le_of_lt (fun h => h.1.le)
  have hge : pay y ≤ pay x := hxy.elim le_of_lt (fun h => h.1.le)
  exact Listing.pointTuple_injective (le_antisymm
    (hxy.resolve_left (not_lt_of_ge hle)).2 (hyx.resolve_left (not_lt_of_ge hge)).2)

/-- Either nothing in the list improves the incumbent, or the fold selects
the least point among the maximizing points. -/
private theorem fold_winner (pay : Plane → ℝ) (L : List Plane)
    (hL : L.Pairwise (fun x y => Listing.pointTuple x ≤ Listing.pointTuple y)) (r : Answer) :
    let a := L.foldl (fun s x => best s (x, pay x)) r
    ((∀ y ∈ L, pay y ≤ r.2) ∧ a = r) ∨
      ∃ x ∈ L, r.2 < pay x ∧
        (∀ y ∈ L, pay y < pay x ∨
          (pay y = pay x ∧ Listing.pointTuple x ≤ Listing.pointTuple y)) ∧ a = (x, pay x) := by
  induction L generalizing r with
  | nil => exact Or.inl ⟨by simp, rfl⟩
  | cons p L ih =>
    obtain ⟨hp, ht⟩ := List.pairwise_cons.mp hL
    let s := best r (p, pay p)
    dsimp only [List.foldl_cons]
    rcases ih ht s with ⟨hbelow, he⟩ | ⟨x, hx, hlt, hmax, he⟩
    · by_cases hr : r.2 < pay p
      · have hs : s = (p, pay p) := ite_eq_left hr
        refine Or.inr ⟨p, List.mem_cons_self, hr, ?_, he.trans hs⟩
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · exact Or.inr ⟨rfl, le_rfl⟩
        · have hb := hbelow y hy
          rw [hs] at hb
          exact (lt_or_eq_of_le hb).imp_right (fun h => ⟨h, hp y hy⟩)
      · have hs : s = r := ite_eq_right hr
        refine Or.inl ⟨?_, he.trans hs⟩
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · exact le_of_not_gt hr
        · simpa only [hs] using hbelow y hy
    · refine Or.inr ⟨x, List.mem_cons_of_mem _ hx,
        (left_le_best r (p, pay p)).trans_lt hlt, ?_, he⟩
      intro y hy
      rcases List.mem_cons.mp hy with hy | hy
      · subst y
        exact Or.inl ((right_le_best r (p, pay p)).trans_lt hlt)
      · exact hmax y hy

theorem winner_eq (D : Block) (c : Trapezoid) (b : ℝ) (r : Answer) :
    let S := leafPoints D.keys c.band.region
    let pay := fun x => b + D.score x
    let a := (D.leaf c b r).1
    ((¬ ∃ x, Wins S pay r x) → a = r) ∧ ∀ x, Wins S pay r x → a = (x, pay x) := by
  let S := leafPoints D.keys c.band.region
  let pay := fun x => b + D.score x
  change ((¬ ∃ x, Wins S pay r x) → (D.leaf c b r).1 = r) ∧
    ∀ x, Wins S pay r x → (D.leaf c b r).1 = (x, pay x)
  rw [(Block.leaf_spec D.agrees_lookup c b r).1]
  simp_rw [← D.agrees_lookup.score]
  rcases fold_winner pay (Listing.enumerate S) (Listing.point_order S) r with
    ⟨hbelow, he⟩ | ⟨x, hx, hlt, hmax, he⟩
  · exact ⟨fun _ => he, fun y hy =>
      (hy.2.1.not_ge (hbelow y (Listing.mem.mpr hy.1))).elim⟩
  · have hw : Wins S pay r x :=
      ⟨Listing.mem.mp hx, hlt, fun y hy => hmax y (Listing.mem.mpr hy)⟩
    refine ⟨fun hn => (hn ⟨x, hw⟩).elim, ?_⟩
    intro y hy
    rw [wins_unique hy hw]
    exact he

end
end Lumii.PlaneCut.Ram.Leaf
