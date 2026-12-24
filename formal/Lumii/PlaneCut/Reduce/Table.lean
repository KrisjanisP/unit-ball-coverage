import Lumii.PlaneCut.Reduce.Half
import Lumii.PlaneCut.Reduce.Stream

/-!
Evaluate a halving decision on list rows. Each already oriented pair
records the kept key first, so its contribution is kept minus discarded.
Sets occur only in the comparison with the halving specification.
The meter is a structural exact-real work charge, not Lean runtime or
bit complexity.
-/

namespace Lumii.PlaneCut.Reduce.Table

noncomputable section

variable {K : Type} [DecidableEq K]

def supports (X : List (List K)) : List (Set K) :=
  X.map fun x => (↑x.toFinset : Set K)

private def listMark (x : List K) (k : K) : ℝ :=
  if x.contains k then 1 else 0

def listDiscrepancy (P : List (K × K)) (x : List K) : ℝ :=
  (P.map fun p => listMark x p.1 - listMark x p.2).sum

def listMixed (R : List (K × K)) (x : List K) : ℕ :=
  (R.filter fun p => x.contains p.1 != x.contains p.2).length

def trial (l : ℕ) (X : List (List K)) (R P : List (K × K)) : ℝ :=
  (X.map fun x => streamed l (listMixed R x) (listDiscrepancy P x)).sum

/-- In addition to the streamed arithmetic, reserve two full membership
scans and four units of local work per pair, and one row accumulation. -/
def rowTrial (l : ℕ) (R P : List (K × K)) (x : List K) : ℝ × ℕ :=
  let v := streamedCounted l (listMixed R x) (listDiscrepancy P x)
  (v.1, v.2 + (P.length + R.length) * (2 * (x.length + 1) + 4) + 1)

def trialCounted (l : ℕ) (X : List (List K)) (R P : List (K × K)) : ℝ × ℕ :=
  X.foldr (fun x acc =>
    let v := rowTrial l R P x
    (v.1 + acc.1, v.2 + acc.2)) (0, 0)

theorem trialCounted_spec (l : ℕ) (X : List (List K)) (R P : List (K × K)) :
    trialCounted l X R P = (trial l X R P, (X.map (fun x => (rowTrial l R P x).2)).sum) := by
  induction X with
  | nil => rfl
  | cons x X ih =>
    simp only [trialCounted, List.foldr_cons] at ih ⊢
    rw [ih]
    rfl

/-- On each pair pay both trials and the comparison, then run only the
chosen continuation. Ties keep the first key. -/
def loopCounted (l : ℕ) (X : List (List K)) : List (K × K) → List (K × K) → List K × ℕ
  | [], _ => ([], 0)
  | p :: R, P =>
    let a := trialCounted l X R (p :: P)
    let b := trialCounted l X R (p.swap :: P)
    let out := if a.1 ≤ b.1 then
      let out := loopCounted l X R (p :: P)
      (p.1 :: out.1, out.2)
    else
      let out := loopCounted l X R (p.swap :: P)
      (p.2 :: out.1, out.2)
    (out.1, a.2 + b.2 + 1 + out.2)

def loop (l : ℕ) (X : List (List K)) (R P : List (K × K)) : List K :=
  (loopCounted l X R P).1

private theorem loop_cons (l : ℕ) (X : List (List K)) (p : K × K) (R P : List (K × K)) :
    loop l X (p :: R) P =
      if trial l X R (p :: P) ≤ trial l X R (p.swap :: P) then
        p.1 :: loop l X R (p :: P)
      else p.2 :: loop l X R (p.swap :: P) := by
  simp only [loop, loopCounted, trialCounted_spec]
  split <;> rfl

private theorem listMark_eq (x : List K) (k : K) :
    listMark x k = mark (↑x.toFinset : Set K) k := by
  by_cases h : k ∈ x <;> simp [listMark, mark, h]

private theorem listMixed_eq (R : List (K × K)) (x : List K) :
    listMixed R x = mixed R (↑x.toFinset : Set K) := by
  unfold listMixed mixed
  congr 1
  apply List.filter_congr
  intro p _
  by_cases h₁ : p.1 ∈ x <;> by_cases h₂ : p.2 ∈ x <;>
    norm_num [swing, mark, h₁, h₂]

omit [DecidableEq K] in
def decided (P : List (K × K)) (U : Set K) : ℝ :=
  (P.map fun p => swing p U).sum

omit [DecidableEq K] in
private theorem decided_cons (p : K × K) (P : List (K × K)) :
    decided (p :: P) = decided P + swing p := by
  funext U
  simp only [decided, List.map_cons, List.sum_cons, Pi.add_apply]
  exact add_comm _ _

omit [DecidableEq K] in
private theorem decided_swap_cons (p : K × K) (P : List (K × K)) :
    decided (p.swap :: P) = decided P - swing p := by
  funext U
  simp only [decided, List.map_cons, List.sum_cons, Pi.sub_apply, swing, Prod.fst_swap,
    Prod.snd_swap]
  ring

private theorem listDiscrepancy_eq (P : List (K × K)) (x : List K) :
    listDiscrepancy P x = decided P (↑x.toFinset : Set K) := by
  simp only [listDiscrepancy, decided, listMark_eq, swing]

open scoped Classical in
theorem trial_eq_estimate (l : ℕ) (X : List (List K)) (R P : List (K × K))
    (hX : (supports X).Nodup) :
    trial l X R P = estimate l (supports X).toFinset R (decided P) := by
  rw [estimate, List.sum_toFinset _ hX]
  simp only [trial, supports, List.map_map, streamed_eq_pascal,
    listMixed_eq, listDiscrepancy_eq]
  rfl

open scoped Classical in
theorem loop_eq_retain_of_decided (l : ℕ) (X : List (List K)) (R P : List (K × K))
    (hX : (supports X).Nodup) :
    loop l X R P = retain l (supports X).toFinset R (decided P) := by
  induction R generalizing P with
  | nil => rfl
  | cons p R ih =>
    rw [loop_cons, retain, trial_eq_estimate l X _ _ hX, trial_eq_estimate l X _ _ hX,
      ih (p :: P), ih (p.swap :: P), decided_cons, decided_swap_cons]

open scoped Classical in
theorem loop_eq_retain (l : ℕ) (X : List (List K)) (R : List (K × K))
    (hX : (supports X).Nodup) :
    loop l X R [] = retain l (supports X).toFinset R 0 :=
  loop_eq_retain_of_decided l X R [] hX

private theorem rowTrial_charge_le (l n : ℕ) (R P : List (K × K)) (x : List K)
    (hx : x.length ≤ n) (hPR : P.length + R.length ≤ n) :
    (rowTrial l R P x).2 ≤ 22 * (1 + n)^2 := by
  have hm : listMixed R x ≤ n := (List.length_filter_le _ R).trans (by omega)
  have hstream := streamed_charge_le l (listMixed R x) (listDiscrepancy P x)
  have hscan : (P.length + R.length) * (2 * (x.length + 1) + 4) ≤
      (1 + n) * (6 * (1 + n)) := Nat.mul_le_mul (by omega) (by omega)
  change (streamedCounted l (listMixed R x) (listDiscrepancy P x)).2 +
    (P.length + R.length) * (2 * (x.length + 1) + 4) + 1 ≤ _
  calc
    _ ≤ 15 * (1 + n) + (1 + n) * (6 * (1 + n)) + 1 :=
      Nat.add_le_add_right
        (Nat.add_le_add (hstream.trans (Nat.mul_le_mul_left 15 (by omega))) hscan) 1
    _ ≤ _ := by nlinarith

theorem trial_charge_le (l n : ℕ) (X : List (List K)) (R P : List (K × K))
    (hX : ∀ x ∈ X, x.length ≤ n) (hPR : P.length + R.length ≤ n) :
    (trialCounted l X R P).2 ≤ X.length * (22 * (1 + n)^2) := by
  rw [trialCounted_spec]
  have h := List.sum_le_sum (l := X) (f := fun x => (rowTrial l R P x).2)
    (g := fun _ => 22 * (1 + n)^2)
    (fun x hx => rowTrial_charge_le l n R P x (hX x hx) hPR)
  simpa only [List.map_const', List.sum_replicate, smul_eq_mul] using h

theorem loop_charge_le_remaining (l n : ℕ) (X : List (List K)) (R P : List (K × K))
    (hX : ∀ x ∈ X, x.length ≤ n) (hPR : P.length + R.length ≤ n) :
    (loopCounted l X R P).2 ≤ R.length * (80 * (1 + X.length) * (1 + n)^2) := by
  induction R generalizing P with
  | nil => simp [loopCounted]
  | cons p R ih =>
    have h₁ : (p :: P).length + R.length ≤ n := by simp only [List.length_cons] at *; omega
    have h₂ : (p.swap :: P).length + R.length ≤ n := h₁
    have ha := trial_charge_le l n X R (p :: P) hX h₁
    have hb := trial_charge_le l n X R (p.swap :: P) hX h₂
    have hstep : (trialCounted l X R (p :: P)).2 + (trialCounted l X R (p.swap :: P)).2 + 1 ≤
        80 * (1 + X.length) * (1 + n)^2 := by
      have hpos : 1 ≤ (1 + n)^2 := Nat.succ_le_of_lt (by positivity)
      calc
        _ ≤ X.length * (22 * (1 + n)^2) + X.length * (22 * (1 + n)^2) + 1 :=
          Nat.add_le_add_right (Nat.add_le_add ha hb) 1
        _ ≤ _ := by nlinarith
    have hsum (Q : List (K × K)) (hQ : Q.length + R.length ≤ n) :
        (trialCounted l X R (p :: P)).2 + (trialCounted l X R (p.swap :: P)).2 + 1 +
          (loopCounted l X R Q).2 ≤ (p :: R).length * (80 * (1 + X.length) * (1 + n)^2) := by
      simpa only [List.length_cons, Nat.succ_mul, Nat.add_comm] using
        Nat.add_le_add hstep (ih Q hQ)
    simp only [loopCounted]
    split
    · exact hsum (p :: P) h₁
    · exact hsum (p.swap :: P) h₂

theorem loop_charge_le (l n : ℕ) (X : List (List K)) (R P : List (K × K))
    (hX : ∀ x ∈ X, x.length ≤ n) (hPR : P.length + R.length ≤ n) :
    (loopCounted l X R P).2 ≤ 80 * (1 + X.length) * (1 + n)^3 := by
  refine (loop_charge_le_remaining l n X R P hX hPR).trans ?_
  calc
    _ ≤ (1 + n) * (80 * (1 + X.length) * (1 + n)^2) := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by ring

end
end Lumii.PlaneCut.Reduce.Table
