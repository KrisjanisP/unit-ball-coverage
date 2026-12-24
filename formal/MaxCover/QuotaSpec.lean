import Lumii.Localize.QuotaSparse
import Lumii.Localize.QuotaPairs

/-! Statement and regression tests for nearest quota profiles. Only the
literal weight scripts below are evaluated; geometric tests use `Solves`. -/

namespace MaxCover.QuotaSpec

open Lumii.Localize.Profile Lumii.Localize.Implicit
open Lumii.Reduction Lumii.ScoreBound Lumii.SphereChart
open Lumii.WeightScript Lumii.Driver.Consensus

noncomputable section
open scoped Classical

section Statements

example {ι : Type} [Fintype ι] (L : List ι) (hL : ∀ i, i ∈ L) (d : ℕ)
    (p : ι → Vec (d+2)) (r : ι → ℝ) (s : ι → Bool) (z : Vec (d+2))
    (hr : ∀ i, 0 ≤ r i) :
    Solves (hitCount p r s) (fun x => dist x z ^ 2) (Fintype.card ι)
      (quotaProfile L d p r s z) :=
  quota_exact L hL d p r s z hr

example {ι : Type} [Fintype ι] (L : List ι) (hL : ∀ i, i ∈ L) (d : ℕ)
    (p : ι → Vec (d+2)) (r : ι → ℝ) (s : ι → Bool) (z : Vec (d+2))
    (hr : ∀ i, 0 ≤ r i) :
    ∀ u ∈ intOffers (placeProfile L d p r s z).compile (fun _ => 1) 0,
      0 ≤ u.2 ∧ u.2 ≤ (Fintype.card ι : ℤ) :=
  quota_keys L hL d p r s z hr

example {I : Type} [Fintype I] (d : ℕ) (p : I → Point (d+2)) (z : Point (d+2))
    (L : List I) (hL : ∀ i, i ∈ L) (hn : L.Nodup) :
    Solves (fun x => (captured p x).card) (fun x => dist x z ^ 2) (Fintype.card I)
      (sparseProfile d p z L) :=
  sparse_exact d p z L hL hn

example {n : ℕ} (p q B : Fin n → Space) (z : Space)
    (hp : Separated p) (hq : Separated q)
    (hc : ∀ i j, B i j ≤ q i j ∧ q i j ≤ B i j + 1)
    (hg : ∀ i k j, B i j < B k j → B i j + 1 < B k j) (hi : Function.Injective B) :
    Solves (fun x => (contacts p q x).card) (fun x => dist x z ^ 2) n (pairProfile p q B z) ∧
      (∀ u ∈ intOffers (quotaBatch 1 (shifts p q) z (online p B)) (fun _ => 1) 0,
        0 ≤ u.2 ∧ u.2 ≤ (n : ℤ)) :=
  pair_exact p q B z hp hq hc hg hi

end Statements

section Stream

private def sqCost (x : ℤ) : ℝ := (x : ℝ)^2

/-- No integer offers at base zero is different from an offer of the
reference `0` with score zero. -/
example :
    intOffers (Code.nop : Code ℤ Unit) (fun _ => 1) 0 = [] ∧
      runSlots sqCost (Code.nop : Code ℤ Unit) (fun _ => 1) 0 = [none] ∧
      runSlots sqCost (Code.offer 0 : Code ℤ Unit) (fun _ => 1) 0 = [some (0,0)] := by
  constructor
  · rfl
  constructor <;> norm_num [runSlots, feed, writeSlot, extend, Lumii.Localize.Profile.scan, choose]

private def tied (e : Expr Unit) : Code ℤ Unit :=
  .bump e (.seq (.offer (-1)) (.offer 1))

/-- Different witnesses with the same cost and count keep the first
offer, both at count zero and at count one. -/
example :
    runSlots sqCost (tied .zero) (fun _ => 1) 1 = [some (-1,0), none] ∧
      runSlots sqCost (tied (.var ())) (fun _ => 1) 1 = [some (-1,1), some (-1,1)] := by
  constructor <;>
    norm_num [runSlots, tied, feed, evalInt, writeSlot, extend, Lumii.Localize.Profile.scan,
      choose, sqCost, Function.update]

private def stream : Code Bool Unit :=
  .seq (.seq (.offer false) (.offer true))
    (.seq (.bump (.var ()) (.seq (.offer false) (.offer true)))
      (.bump (.add (.var ()) (.var ())) (.offer true)))

private def level (x : Bool) : ℕ := if x then 2 else 1
private def nearFalse (x : Bool) : ℝ := if x then 1 else 0

/-- Both witnesses occur below their actual levels. The final count-two
offer is streamed after the count-one block, with the original base restored. -/
example :
    intOffers stream (fun _ => 1) 0 =
      [(false,0), (true,0), (false,1), (true,1), (true,2)] := rfl

/-- Quotas zero and one prefer the closer witness at count one; quota two
uses the costlier witness, and quota three is infeasible inside the table. -/
example :
    runSlots nearFalse stream (fun _ => 1) 3 =
      [some (false,1), some (false,1), some (true,2), none] := by
  norm_num [runSlots, stream, feed, evalInt, writeSlot, extend, Lumii.Localize.Profile.scan,
    choose, nearFalse, Function.update]

/-- Equal costs at different reported counts favor the larger count,
so neither the count-zero nor the count-one underestimate survives. -/
example :
    runSlots (fun _ => 0) stream (fun _ => 1) 3 =
      [some (true,2), some (true,2), some (true,2), none] := by
  norm_num [runSlots, stream, feed, evalInt, writeSlot, extend, Lumii.Localize.Profile.scan,
    choose, Function.update]

example : Solves level nearFalse 3 (runSlots nearFalse stream (fun _ => 1) 3) := by
  apply runSlots_solves
  · change Dominates level nearFalse
      [(false,0), (true,0), (false,1), (true,1), (true,2)]
    constructor
    · rintro ⟨x, k⟩ h
      cases x <;> simp [level] at h ⊢ <;> omega
    · intro x
      cases x
      · exact ⟨(false,1), by simp, le_rfl, le_rfl⟩
      · exact ⟨(true,2), by simp, le_rfl, le_rfl⟩
  · intro x
    cases x <;> decide

end Stream

section Geometry

private theorem entry_unique {X : Type} {count : X → ℕ} {cost : X → ℝ} {N q : ℕ}
    {out : List (Option (X × ℕ))} (h : Solves count cost N out)
    {y : X} (hy : q ≤ count y)
    (hu : ∀ x, q ≤ count x → cost x ≤ cost y → x = y) :
    out[q]?.getD none = some (y, count y) := by
  have hq := h.2 q
  cases he : out[q]?.getD none with
  | none =>
    rw [he] at hq
    exact (not_lt_of_ge hy (hq y)).elim
  | some u =>
    rw [he] at hq
    obtain ⟨x, k⟩ := u
    have hxy := hu x (hq.2.1.trans_eq hq.1) (hq.2.2 y hy).1
    exact congrArg some (Prod.ext hxy (hq.1.trans (congrArg count hxy)))

private theorem entry_reference {X : Type} [MetricSpace X] {count : X → ℕ} {N q : ℕ}
    {out : List (Option (X × ℕ))} {z : X}
    (h : Solves count (fun x => dist x z ^ 2) N out) (hz : q ≤ count z) :
    out[q]?.getD none = some (z, count z) := by
  refine entry_unique h hz fun x _ hx => dist_eq_zero.mp ?_
  rw [dist_self] at hx
  nlinarith [dist_nonneg (x := x) (y := z)]

private theorem entry_infeasible {X : Type} {count : X → ℕ} {cost : X → ℝ} {N q : ℕ}
    {out : List (Option (X × ℕ))} (h : Solves count cost N out) (hq : ∀ x, count x < q) :
    out[q]?.getD none = none := by
  have hs := h.2 q
  cases he : out[q]?.getD none with
  | none => rfl
  | some u =>
    rw [he] at hs
    exact (not_lt_of_ge (hs.2.1.trans_eq hs.1) (hq u.1)).elim

/-- The empty family still has a feasible quota-zero witness at its reference. -/
example :
    (quotaProfile ([] : List (Fin 0)) 0 (fun _ => 0) (fun _ => 0) (fun _ => true) 0)[0]?.getD
      none = some (0,0) := by
  have h := quota_exact ([] : List (Fin 0)) (fun i => Fin.elim0 i) 0
    (fun _ => 0) (fun _ => 0) (fun _ => true) 0 (fun i => Fin.elim0 i)
  have hz : hitCount (fun _ : Fin 0 => (0 : Vec 2)) (fun _ => 0) (fun _ => true) 0 = 0 := by
    simp [hitCount]
  simpa only [hz] using entry_reference (q := 0) h (Nat.zero_le _)

private def tips : Fin 2 → Vec 2 := ![!₂[-1,0], !₂[1,0]]

private theorem tips_count (x : Vec 2) (h : 2 ≤ hitCount tips (fun _ => 1) (fun _ => true) x) :
    x = 0 := by
  have hall : (Finset.univ.filter fun i => ballHit (tips i) 1 true x) = Finset.univ := by
    refine Finset.eq_univ_of_card _ (le_antisymm (Finset.card_le_univ _) ?_)
    simpa [hitCount] using h
  have hi (i : Fin 2) : dist x (tips i) ^ 2 ≤ 1 := by
    have hm : i ∈ Finset.univ.filter fun i => ballHit (tips i) 1 true x := by
      rw [hall]; exact Finset.mem_univ i
    have hd : dist x (tips i) ≤ 1 := by simpa [ballHit] using hm
    nlinarith [dist_nonneg (x := x) (y := tips i)]
  have h0 := hi 0
  have h1 := hi 1
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity)] at h0 h1
  simp [tips, Fin.sum_univ_two, Real.dist_eq, sq_abs] at h0 h1
  ext j
  fin_cases j
  · simp; nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  · simp; nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]

private theorem tips_zero : hitCount tips (fun _ => 1) (fun _ => true) 0 = 2 := by
  have h (i : Fin 2) : dist (0 : Vec 2) (tips i) ≤ 1 := by
    fin_cases i <;> simp [tips, EuclideanSpace.dist_eq, Fin.sum_univ_two]
  rw [hitCount, Finset.filter_true_of_mem fun i _ => by simpa [ballHit] using h i]
  rfl

/-- Two unit disks tangent at the origin. From any reference, however far,
quota two returns their single contact; quota three is infeasible. -/
example (z : Vec 2) :
    let out := quotaProfile (List.finRange 2) 0 tips (fun _ => 1) (fun _ => true) z
    out[2]?.getD none = some (0,2) ∧ out[3]?.getD none = none := by
  have h := quota_exact (List.finRange 2) List.mem_finRange 0 tips (fun _ => 1)
    (fun _ => true) z (fun _ => zero_le_one)
  refine ⟨?_, entry_infeasible h fun x => ?_⟩
  · have := entry_unique (q := 2) h (y := 0) tips_zero.ge fun x hx _ => tips_count x hx
    rwa [tips_zero] at this
  · exact (Nat.lt_succ_of_le (by
      simpa [hitCount] using Finset.card_le_univ
        (Finset.univ.filter fun i => ballHit (tips i) 1 true x)))

/-- A zero-radius ball beside a zero-radius exterior with the same centre.
The exterior is the whole plane, so quota one costs nothing, while quota two
forces the singleton. -/
example (z : Vec 2) (hz : z ≠ 0) :
    let out := quotaProfile (List.finRange 2) 0 (fun _ => 0) (fun _ => 0) ![true,false] z
    out[1]?.getD none = some (z,1) ∧ out[2]?.getD none = some (0,2) := by
  have hc (x : Vec 2) : hitCount (fun _ : Fin 2 => (0 : Vec 2)) (fun _ => 0) ![true,false] x =
      if x = 0 then 2 else 1 := by
    have hu : (Finset.univ : Finset (Fin 2)) = {0,1} := rfl
    by_cases hx : x = 0
    · simp [hitCount, ballHit, hu, hx, Finset.filter_insert, Finset.filter_singleton]
    · simp [hitCount, ballHit, hu, hx, Finset.filter_insert, Finset.filter_singleton]
  have h := quota_exact (List.finRange 2) List.mem_finRange 0 (fun _ => (0 : Vec 2)) (fun _ => 0)
    ![true,false] z (fun _ => le_rfl)
  constructor
  · have := entry_reference (q := 1) h (by simp [hc, hz])
    simpa [hc, hz] using this
  · have := entry_unique (q := 2) h (y := 0) (by simp [hc]) fun x hx _ => by
      by_contra hne
      simp [hc, hne] at hx
    simpa [hc] using this

end Geometry

end
end MaxCover.QuotaSpec
