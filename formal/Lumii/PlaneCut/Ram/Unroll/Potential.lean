import Lumii.PlaneCut.Ram.Unroll.Words
import Lumii.PlaneCut.Reduce.SelectCost

/-!
Unroll the picker potential into scalar arithmetic. The slot list `L`
retains multiplicities. Only the pool sums use its distinct listing `K`.
-/

namespace Lumii.PlaneCut.Ram.Unroll

open Reduce

variable {n : ℕ}

noncomputable def decode (v : Fin n → ℝ) (L : List (Site n)) : List Key :=
  L.map (fun k => k.val v)

private def sumE {α : Type} (L : List α) (f : α → Expr n) : Expr n :=
  L.foldr (fun a z => (f a).add z) .zero

private def countE (L : List (Site n)) (p : Site n → Expr n) : Expr n :=
  sumE L fun a => chooseE (p a) .one .zero

private def weightE (L : List (Site n)) (a : Site n) : Expr n :=
  .div (countE L fun b => b.eqE a) (literal L.length)

private def massE (L K : List (Site n)) (p : Site n → Expr n) : Expr n :=
  sumE K fun a => chooseE (p a) (weightE L a) .zero

private def pairsE (r : Site n → Site n → Expr n) : List (Site n) → Expr n
  | [] => .zero
  | a :: P => .add (countE P (r a)) (pairsE r P)

private def rateE (r : Site n → Site n → Expr n) (L K : List (Site n)) : Expr n :=
  .div (sumE K fun a => (weightE L a).mul (massE L K (r a))) (literal 2)

private def pairMeanE (r : Site n → Site n → Expr n) (L K : List (Site n))
    (i : ℕ) (P : List (Site n)) : Expr n :=
  let j : Expr n := literal i
  .add (.add (pairsE r P) (j.mul (sumE P fun a => massE L K (r a))))
    ((j.mul (j.sub .one)).mul (rateE r L K))

private def powE (a : Expr n) : ℕ → Expr n
  | 0 => .one
  | i + 1 => .mul (powE a i) a

private def scaleE (t : ℕ) (d : Expr n) : Expr n :=
  chooseE (eqE d .zero) .one (.mul (.mul (literal 4) (powE (literal t) 2)) d)

private def containsE (B : List (Site n)) (a : Site n) : Expr n :=
  Expr.any B fun b => b.eqE a

private def rowMissE (L K : List (Site n)) (ρ i : ℕ) (P B : List (Site n)) : Expr n :=
  let m := massE L K (containsE B)
  let threshold : Expr n := .div .one (.mul (literal 4) (literal ρ))
  chooseE (threshold.strict m)
    (chooseE (allE P fun a => notE (containsE B a)) (powE (.sub .one m) i) .zero) .zero

/-- Scalar syntax for the sum of row misses and the normalized pair mean. -/
def potential (r : Site n → Site n → Expr n) (ρ t : ℕ) (L K : List (Site n))
    (X : List (List (Site n))) (i : ℕ) (P : List (Site n)) : Expr n :=
  .add (sumE X (rowMissE L K ρ i P))
    (.div (pairMeanE r L K i P) (scaleE t (rateE r L K)))

open scoped Classical

private theorem val_sumE {α β : Type} {v : Fin n → ℝ} (L : List α)
    (d : α → β) (f : α → Expr n) (g : β → ℝ) (h : ∀ a, (f a).val v = g (d a)) :
    (sumE L f).val v = ((L.map d).map g).sum := by
  induction L with
  | nil => simp [sumE, Expr.val]
  | cons a L ih =>
    change ((f a).add (sumE L f)).val v = _
    rw [Expr.val, h, ih, List.map_cons, List.map_cons, List.sum_cons]

variable {v : Fin n → ℝ} {L K : List (Site n)}

private theorem val_poolSum (hK : decode v K = Listing.enumerate (decode v L).toFinset)
    (f : Site n → Expr n) (g : Key → ℝ) (h : ∀ a, (f a).val v = g (a.val v)) :
    (sumE K f).val v = ∑ k ∈ (decode v L).toFinset, g k := by
  have hn : (decode v K).Nodup := hK.symm ▸ Listing.nodup _
  have he : (decode v K).toFinset = (decode v L).toFinset := by
    rw [hK]
    ext
    simp
  rw [← he, List.sum_toFinset g hn]
  exact val_sumE K (fun a => a.val v) f g h

private theorem val_countE (A : List (Site n)) (p : Site n → Expr n) (q : Key → Bool)
    (h : ∀ a, (p a).yes v ↔ q (a.val v) = true) :
    (countE A p).val v = (((decode v A).filter q).length : ℝ) := by
  induction A with
  | nil => simp [countE, sumE, Expr.val, decode]
  | cons a A ih =>
    change ((chooseE (p a) .one .zero).add (countE A p)).val v =
      (((a.val v :: decode v A).filter q).length : ℝ)
    rw [Expr.val, val_chooseE, ih, List.filter_cons]
    by_cases ha : q (a.val v) = true <;> simp [h, ha, Expr.val, add_comm]

private theorem val_weightE (A : List (Site n)) (a : Site n) :
    (weightE A a).val v = weight (decode v A) (a.val v) := by
  -- `weight` was defined for generic keys with classical equality.
  let : DecidableEq Key := Classical.decEq _
  let : BEq Key := instBEqOfDecidableEq
  have hl : (decode v A).length = A.length := List.length_map _
  rw [weightE, Expr.val, val_literal, weight, hl, List.count_eq_length_filter]
  refine congrArg (· / (A.length : ℝ)) (val_countE A _ _ ?_)
  intro b
  simp

private theorem val_massE (hK : decode v K = Listing.enumerate (decode v L).toFinset)
    (p : Site n → Expr n) (q : Key → Prop) [DecidablePred q]
    (h : ∀ a, (p a).yes v ↔ q (a.val v)) :
    (massE L K p).val v = ∑ k ∈ (decode v L).toFinset.filter q, weight (decode v L) k := by
  rw [massE, Finset.sum_filter]
  refine val_poolSum hK _ _ ?_
  intro a
  simp only [val_chooseE, h, val_weightE, Expr.val]

variable {r : Site n → Site n → Expr n} {s : Key → Key → Prop}

private theorem val_pairsE (hr : ∀ a b, (r a b).yes v ↔ s (a.val v) (b.val v))
    (P : List (Site n)) :
    (pairsE r P).val v = (Sample.pairsIn s (decode v P) : ℝ) := by
  induction P with
  | nil => simp [pairsE, Expr.val, decode, Sample.pairsIn]
  | cons a P ih =>
    change (pairsE r (a :: P)).val v = (Sample.pairsIn s (a.val v :: decode v P) : ℝ)
    rw [pairsE, Expr.val, ih, Sample.pairsIn, Nat.cast_add]
    rw [val_countE P (r a) (fun b => decide (s (a.val v) b)) (by simp [hr])]

private theorem val_rateE (hr : ∀ a b, (r a b).yes v ↔ s (a.val v) (b.val v))
    (hK : decode v K = Listing.enumerate (decode v L).toFinset) :
    (rateE r L K).val v = Sample.rate (decode v L).toFinset (weight (decode v L)) s := by
  rw [rateE, Expr.val, val_literal, Nat.cast_ofNat, Sample.rate]
  refine congrArg (· / 2) (val_poolSum hK _ _ ?_)
  intro a
  rw [Expr.val, val_weightE, Sample.mass]
  exact congrArg (weight (decode v L) (a.val v) * ·) (val_massE hK _ _ (hr a))

private theorem val_pairMeanE (hr : ∀ a b, (r a b).yes v ↔ s (a.val v) (b.val v))
    (hK : decode v K = Listing.enumerate (decode v L).toFinset) (i : ℕ) (P : List (Site n)) :
    (pairMeanE r L K i P).val v =
      Sample.pairMean (decode v L).toFinset (weight (decode v L)) s i (decode v P)
        (Sample.pairsIn s (decode v P)) := by
  have hsum : (sumE P fun a => massE L K (r a)).val v =
      ((decode v P).map fun k =>
        Sample.mass (decode v L).toFinset (weight (decode v L)) {b | s k b}).sum := by
    refine val_sumE P (fun a => a.val v) _ _ ?_
    intro a
    exact val_massE hK _ _ (hr a)
  simp only [pairMeanE, Expr.val, val_pairsE hr, val_literal, hsum, val_rateE hr hK,
    Sample.pairMean]

private theorem val_powE (a : Expr n) (i : ℕ) :
    (powE a i).val v = a.val v ^ i := by
  induction i with
  | zero => simp [powE, Expr.val]
  | succ i ih => rw [powE, Expr.val, ih, pow_succ]

private theorem val_scaleE (t : ℕ) (d : Expr n) :
    (scaleE t d).val v = Sample.scale t (d.val v) := by
  simp only [scaleE, val_chooseE, yes_eqE, Expr.val, val_powE, val_literal, Nat.cast_ofNat,
    Sample.scale]

private theorem pickerDiv_eq (a b : ℝ) : Table.pickerDiv a b = a / b := by
  by_cases h : b = 0 <;> simp [Table.pickerDiv, h]

private theorem yes_containsE (B : List (Site n)) (a : Site n) :
    (containsE B a).yes v ↔ (decode v B).contains (a.val v) = true := by
  simp only [containsE, Expr.yes_any, Site.yes_eqE, List.contains_iff_mem, decode, List.mem_map]

private theorem val_rowMissE (hK : decode v K = Listing.enumerate (decode v L).toFinset)
    (ρ i : ℕ) (P B : List (Site n)) :
    (rowMissE L K ρ i P B).val v =
      Table.rowMiss (decode v L).toFinset (weight (decode v L)) ρ i (decode v P) (decode v B) := by
  have hm : (massE L K (containsE B)).val v =
      Table.rowMass (decode v L).toFinset (weight (decode v L)) (decode v B) :=
    val_massE hK _ _ (yes_containsE B)
  have ha : (allE P fun a => notE (containsE B a)).yes v ↔
      (decode v P).all (fun k => !(decode v B).contains k) = true := by
    simp only [yes_allE, yes_notE, yes_containsE, List.all_eq_true, decode,
      List.forall_mem_map, Bool.not_eq_true', Bool.eq_false_iff]
  simp only [rowMissE, val_chooseE, Expr.yes_strict, Expr.val, val_literal, Nat.cast_ofNat,
    hm, ha, val_powE, Table.rowMiss, pickerDiv_eq]

theorem val_potential (r : Site n → Site n → Expr n) (ρ t : ℕ) (L K : List (Site n))
    (X : List (List (Site n))) (i : ℕ) (P : List (Site n)) (v : Fin n → ℝ) (c : Trapezoid)
    (hr : ∀ a b, (r a b).yes v ↔ finiteMeet c.band.region (a.val v) (b.val v))
    (hK : decode v K = Listing.enumerate (decode v L).toFinset) :
    (potential r ρ t L K X i P).val v =
      Table.rowsPotential c ρ t (decode v L) (X.map (decode v)) i (decode v P) := by
  simp only [potential, Expr.val, val_pairMeanE hr hK, val_scaleE, val_rateE hr hK,
    Table.rowsPotential, pickerDiv_eq]
  exact congrArg (· + _) (val_sumE X (decode v) _ _ (val_rowMissE hK ρ i P))

end Lumii.PlaneCut.Ram.Unroll
