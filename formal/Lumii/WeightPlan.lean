import Lumii.WeightScript
import Lumii.PlaneCut.Stopped

/-!
Compile the stopped traversal before the weights are known. The script
preserves the solver's order of offers, including the initial corner.
The costs here count arithmetic on weights, bank entries and offers.
-/

open Lumii.SphereChart Lumii.PlaneCut Lumii.PlanarCandidates

namespace Lumii.WeightScript
noncomputable section

variable {X : Type*}

private def shift (b : ℝ) (r : X × ℝ) : X × ℝ := (r.1, b + r.2)

private theorem shift_best (b : ℝ) (r s : X × ℝ) :
    shift b (best r s) = best (shift b r) (shift b s) := by
  simp only [shift, best, add_lt_add_iff_left]
  split <;> rfl

private theorem run_shift {I : Type} (p : Code X I) (w : I → ℝ) (b c : ℝ) (acc : X × ℝ) :
    p.run w (b + c) (shift b acc) = shift b (p.run w c acc) := by
  induction p generalizing c acc with
  | nop => rfl
  | offer x => exact (shift_best b acc (x, c)).symm
  | seq p q ihp ihq => simp only [Code.run, ihp, ihq]
  | bump d p ih => simp only [Code.run, add_assoc, ih]
  | bank S f p ih => simp only [Code.run, ih]

private def keep (tag : Plane → X) (acc : X × ℝ) (r : Answer) : X × ℝ :=
  best acc (tag r.1, r.2)

private theorem keep_best (tag : Plane → X) (acc : X × ℝ) (r s : Answer) :
    keep tag acc (best r s) = best (keep tag acc r) (tag s.1, s.2) := by
  simp only [keep, best_map, best_assoc]

private theorem batch_keep {A : Type} (tag : Plane → X) (acc : X × ℝ) (L : List A)
    (f : A → Code X Wire) (w : Wire → ℝ) (c : ℝ) (step : Answer → A → Answer)
    (r : Answer) (h : ∀ a r, (f a).run w c (keep tag acc r) = keep tag acc (step r a)) :
    (Code.batch L f).run w c (keep tag acc r) = keep tag acc (L.foldl step r) := by
  rw [Code.run_batch]
  induction L generalizing r with
  | nil => rfl
  | cons a L ih => rw [List.foldl_cons, List.foldl_cons, h, ih]

private def traverse {ι : Type} (tag : Plane → X) (P : Plan ι) :
    ℕ → ι → Finset Key → Code X Wire
  | 0, i, F =>
    .batch (Listing.enumerate (leafPoints F (P.cell i))) fun x =>
      .bump (pointExpr F x) (.offer (tag x))
  | n+1, i, F =>
    .seq (.batch (P.cuts i) (feature tag F)) (.batch (P.children i) fun u =>
      let G := conflicts F (P.cell u)
      .bump (pointExpr (F \ G) (P.probe u)) (traverse tag P n u G))

private theorem traverse_run {ι : Type} (tag : Plane → X) (P : Plan ι) (w v : Weight)
    (n : ℕ) (i : ι) (F : Finset Key) (c : ℝ) (acc : X × ℝ) (r : Answer) :
    (traverse tag P n i F).run (pack w v) c (keep tag acc r) =
      keep tag acc (visit P w v n i F c r) := by
  induction n generalizing i F c r with
  | zero =>
    rw [traverse, visit]
    apply batch_keep
    intro x a
    simp only [Code.run, pointExpr_eval, keep_best]
  | succ n ih =>
    have cuts := batch_keep tag acc (P.cuts i) (feature tag F) (pack w v) c
      (fun a f => best a (f.search F w v c)) r (by
        intro f a
        rw [feature_run, keep_best])
    rw [traverse, Code.run, cuts, visit]
    apply batch_keep
    intro u a
    simp only [Code.run, pointExpr_eval, ih]

/-- Offer the exterior score first, without changing the root's offset. -/
def plan {X : Type*} (tag : Plane → X) (S : Finset Key) : Code X Wire :=
  if S = ∅ then .offer (tag 0) else
    let B := Stopped.builder
    let corner := point (boxRadius S) (boxRadius S)
    .seq (.bump (Expr.sum S fun k => .var (k, false)) (.offer (tag corner)))
      (traverse tag B.plan (Nat.log B.ρ S.card) (B.start S) S)

private theorem plan_run_zero (tag : Plane → X) (S : Finset Key) (w v : Weight)
    (hp : Positive S) (acc : X × ℝ) :
    (plan tag S).run (pack w v) 0 acc = keep tag acc (Stopped.solve S w v) := by
  unfold plan Stopped.solve Trapezoid.solve
  split
  · rfl
  · rw [Trapezoid.run_eq_visit Stopped.builds ⟨fun _ => rfl, fun _ => rfl⟩ hp w v
      (Builder.start_record Stopped.builds.toDraws hp)]
    simp only [Code.run, Expr.eval_sum, Expr.eval, pack, Bool.false_eq_true, ite_false, zero_add]
    exact traverse_run tag _ w v _ _ _ _ acc (point (boxRadius S) (boxRadius S), ∑ k ∈ S, v k)

theorem plan_run {X : Type*} (tag : Plane → X) (S : Finset Key) (w v : Weight)
    (hp : Positive S) (b : ℝ) (acc : X × ℝ) :
    (plan tag S).run (pack w v) b acc =
      best acc (tag (Stopped.solve S w v).1, b + (Stopped.solve S w v).2) := by
  have h := run_shift (plan tag S) (pack w v) b 0 (shift (-b) acc)
  rw [plan_run_zero tag S w v hp, keep, shift_best] at h
  simpa only [shift, add_zero, add_neg_cancel_left] using h

/-! Each item in a batch pays a uniform local charge and, for a child,
the work below it. The list sum retains multiplicities. -/

private theorem batch_cost_le {A : Type} (L : List A) (f : A → Code X Wire)
    (u : ℝ) (g : A → ℝ) (h : ∀ a ∈ L, ((f a).cost : ℝ) ≤ u + g a) :
    ((Code.batch L f).cost : ℝ) ≤ (L.length : ℝ) * u + (L.map g).sum := by
  rw [Code.cost_batch]
  induction L with
  | nil => simp
  | cons a L ih =>
    have ha := h a (by simp)
    have hl := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    simp only [List.map_cons, List.sum_cons, Nat.cast_add, List.length_cons, Nat.cast_one]
    linarith only [ha, hl]

private theorem batch_cost_flat {A : Type} (L : List A) (f : A → Code X Wire)
    (u : ℝ) (h : ∀ a, ((f a).cost : ℝ) ≤ u) :
    ((Code.batch L f).cost : ℝ) ≤ (L.length : ℝ) * u := by
  simpa [List.map_const] using batch_cost_le L f u (fun _ => 0)
    (fun a _ => by simpa using h a)

private def unitCost (F : Finset Key) : ℝ := 45 * ((F.card : ℝ) + 1)

private theorem point_charge (F G : Finset Key) (x : Plane) (h : G ⊆ F) :
    (((pointExpr G x).cost + 1 + 1 : ℕ) : ℝ) ≤ unitCost F := by
  have hp := pointExpr_cost G x
  have hc := Finset.card_le_card h
  unfold unitCost
  exact_mod_cast (show (pointExpr G x).cost + 1 + 1 ≤ 45 * (F.card + 1) by omega)

/-- Sum of the leaf and split allowances; only one is needed on any call. -/
private def nodeFactor (B : Builder Trapezoid) : ℝ :=
  ((1 + (B.ρ : ℝ) + 2 * (B.ρ : ℝ)^2) +
    B.factor * (1 + (B.t : ℝ) + (B.t : ℝ)^2)) * 45

private def charge (B : Builder Trapezoid) (a : Cursor Trapezoid) : ℝ :=
  nodeFactor B * ((a.active.card : ℝ) + 1)

private theorem leaf_charge (tag : Plane → X) (B : Builder Trapezoid) (a : Cursor Trapezoid)
    (hs : (a.active.card : ℝ) ≤ B.ρ) :
    ((traverse tag B.plan 0 a a.active).cost : ℝ) ≤ charge B a := by
  classical
  let F := a.active
  let L := leafPoints F (B.plan.cell a)
  have hL : L.card ≤ 1 + F.card + 2 * F.card^2 :=
    (Finset.card_filter_le _ _).trans (card_witnesses_le F)
  have hρ : (L.card : ℝ) ≤ 1 + (B.ρ : ℝ) + 2 * (B.ρ : ℝ)^2 := by
    have h : (L.card : ℝ) ≤ 1 + (F.card : ℝ) + 2 * (F.card : ℝ)^2 := by exact_mod_cast hL
    exact h.trans (by gcongr)
  rw [traverse]
  refine (batch_cost_flat _ _ (unitCost F) (fun x => ?_)).trans ?_
  · simp only [Code.cost]
    exact point_charge F F x (Finset.Subset.refl _)
  · rw [Listing.length, charge, nodeFactor, mul_assoc]
    exact mul_le_mul_of_nonneg_right (hρ.trans (le_add_of_nonneg_right (by positivity)))
      (by unfold unitCost; positivity)

private theorem traverse_cost (tag : Plane → X) {B : Builder Trapezoid} {S : Finset Key}
    (hb : Builds B) (hp : Positive S) (hs : S.Nonempty)
    (n j : ℕ) (hj : j + n = Nat.log B.ρ S.card) (a : Cursor Trapezoid)
    (ha : a ∈ B.plan.level (B.start S) j) :
    ((traverse tag B.plan n a a.active).cost : ℝ) ≤ B.plan.dfsWork (charge B) n a := by
  induction n generalizing j a with
  | zero =>
    rw [Nat.add_zero] at hj
    subst j
    rw [Plan.dfsWork]
    apply leaf_charge
    have load : B.plan.load S a = a.active.card :=
      congrArg Finset.card (Builder.level_record hb hp ha).active.symm
    rw [← load]
    exact ((Builder.schedule hb hp hs).leaf_load ha).le
  | succ n ih =>
    have total := (Builder.step hb hp (Builder.level_record hb hp ha)).2.2
    have cuts := batch_cost_flat (B.plan.cuts a) (feature tag a.active) (unitCost a.active)
      (fun f => by unfold unitCost; exact_mod_cast feature_cost tag a.active f)
    rw [traverse, Code.cost, Nat.cast_add, Plan.dfsWork]
    refine (add_le_add cuts (batch_cost_le _ _ (unitCost a.active)
      (B.plan.dfsWork (charge B) n) ?_)).trans ?_
    · intro u hu
      have hu' : u ∈ B.plan.level (B.start S) (j+1) :=
        List.mem_flatMap.mpr ⟨a, ha, hu⟩
      have sub := ih (j+1) (by omega) u hu'
      obtain ⟨t, _, rfl⟩ := List.mem_map.mp hu
      simp only [Code.cost, Nat.cast_add]
      apply add_le_add _ sub
      have h := point_charge a.active
        (a.active \ conflicts a.active (B.cell t)) (B.probe t) Finset.sdiff_subset
      push_cast at h
      exact le_trans (le_add_of_nonneg_right zero_le_one) h
    · rw [← add_assoc, ← add_mul, charge, nodeFactor, mul_assoc]
      exact add_le_add_left (mul_le_mul_of_nonneg_right
        (total.trans (le_add_of_nonneg_left (by positivity))) (by unfold unitCost; positivity)) _

private theorem root_cost (tag : Plane → X) {B : Builder Trapezoid} {S : Finset Key}
    (hb : Builds B) (hp : Positive S) (hs : S.Nonempty) :
    ((traverse tag B.plan (Nat.log B.ρ S.card) (B.start S) S).cost : ℝ) ≤
      Trapezoid.workFactor B (nodeFactor B) 0 * (S.card : ℝ)^2 := by
  refine (traverse_cost tag hb hp hs _ 0 (Nat.zero_add _) (B.start S)
    (by simp [Plan.level])).trans ?_
  apply (Builder.schedule hb hp hs).quadratic (charge B) (nodeFactor B) 0
    (by unfold nodeFactor; positivity)
  intro j _ a ha
  have load : B.plan.load S a = a.active.card :=
    congrArg Finset.card (Builder.level_record hb hp ha).active.symm
  rw [load, pow_zero, mul_one, charge]

private theorem work_nonneg (B : Builder Trapezoid) :
    0 ≤ Trapezoid.workFactor B (nodeFactor B) 0 := by
  have hw : 0 ≤ Cost.workSeries (B.ρ : ℝ) 0 := by
    unfold Cost.workSeries
    exact tsum_nonneg fun _ => by positivity
  unfold Trapezoid.workFactor nodeFactor
  rw [pow_zero]
  positivity

/-- Two extra units in the coefficient cover the initial sum, bump and offer. -/
def planFactor : ℝ :=
  2 + Trapezoid.workFactor Stopped.builder (nodeFactor Stopped.builder) 0

theorem planFactor_nonneg : 0 ≤ planFactor :=
  add_nonneg (by norm_num) (work_nonneg _)

theorem plan_cost {X : Type*} (tag : Plane → X) (S : Finset Key) (hp : Positive S) :
    ((plan tag S).cost : ℝ) ≤ planFactor * ((S.card : ℝ) + 1)^2 := by
  unfold plan
  split
  · rename_i h
    subst S
    simp only [Code.cost, Nat.cast_one, Finset.card_empty, Nat.cast_zero, zero_add, one_pow, mul_one]
    exact le_trans (by norm_num : (1 : ℝ) ≤ 2) (le_add_of_nonneg_right (work_nonneg _))
  · rename_i h
    simp only [Code.cost, Expr.cost_sum, Expr.cost, Finset.sum_const_zero, add_zero,
      Nat.cast_add, Nat.cast_one]
    rw [planFactor, add_mul]
    refine add_le_add ?_ ((root_cost tag Stopped.builds hp (Finset.nonempty_iff_ne_empty.mpr h)).trans
      (mul_le_mul_of_nonneg_left ?_ (work_nonneg _)))
    · nlinarith [Nat.cast_nonneg (α := ℝ) S.card]
    · gcongr
      exact le_add_of_nonneg_right zero_le_one

end
end Lumii.WeightScript
