import Lumii.PlaneCut.Wall.Drawing

/-! Structural scan charges for the stopped drawing. Reuse the tables from
earlier stages and use membership already guaranteed by a product or filter.
A charge counts records and predicate visits, bundling fixed-size tests.
It does not bound Lean evaluation, real arithmetic, or machine words. -/

open Set Lumii.SphereChart

namespace Lumii.PlaneCut.Wall
noncomputable section
open scoped Classical

private def columnScan (n y : ℕ) : ℕ :=
  y ^ 2 * (1 + y + n ^ 2 * (1 + n))

/-- The mark-generation test scans at most two contacts per pair, not the plane. -/
private def meetingPairs (c : Trapezoid) (H : Finset Key) : Finset (Key × Key) :=
  (H ×ˢ H).filter fun z => finiteMeet c.band.region z.1 z.2

private theorem meetingPairs_eq (c : Trapezoid) (H : Finset Key) :
    meetingPairs c H = pairs H c.band.region := by
  ext z
  simp [meetingPairs, pairs, finiteMeet_eq, meet]

private def scanTotal (s n p m x w b fibre : ℕ) : ℕ :=
  let rawMarks := 8 * s + 2 * p
  (2 * s + 2) + s ^ 2 + rawMarks * (1 + n) + (m + 2) +
    x * (1 + n) + fibre + (w + 2 * w) + n * x * (1 + n + 2 * w) +
    b * (1 + n) + (n + n ^ 2) * x ^ 2 * (3 + x) * (1 + n + b)

/-- Charge token slots, all ordered sample pairs, up to eight raw mark slots
per key and two per meeting pair, mark checks, and column construction.
At each column, form the heights and charge all height pairs for adjacency
and blocking. Then charge walls and their ends, all token-column break tests,
and node tests on breaks. For arcs and faces, test both endpoints, the
midpoint and the intervening columns of every candidate strip. The square
reserves pairwise list comparisons for deduplication (or ordering); the
charge does not rely on the number of surviving arcs or faces. -/
def scanSize (c : Trapezoid) (H : Finset Key) : ℕ :=
  let n := (tokens c H).card
  let X := columns c H
  let fibre := ∑ x ∈ X, columnScan n (levels c H x).card
  (1 + scanTotal H.card n (meetingPairs c H).card (marks c H).card X.card
    (walls c H).card (breaks c H).card fibre) ^ 2

/-- A sample-only cap for the structural scan charge. -/
def scanCap (t : ℕ) : ℕ :=
  let n := 2 * t + 2
  let m := 8 * t + 2 * t ^ 2
  let x := m + 2
  let w := 2 * m
  let b := m + 2 * w
  (1 + scanTotal t n (t ^ 2) m x w b (x * columnScan n n)) ^ 2

theorem scanSize_le (c : Trapezoid) (H : Finset Key) (t : ℕ) (h : H.card ≤ t) :
    scanSize c H ≤ scanCap t := by
  let n := 2 * t + 2
  let m := 8 * t + 2 * t ^ 2
  let x := m + 2
  let w := 2 * m
  let b := m + 2 * w
  have hn : (tokens c H).card ≤ n := (tokens_card c H).trans (by dsimp [n]; gcongr)
  have hp : (meetingPairs c H).card ≤ t ^ 2 := by
    unfold meetingPairs
    apply (Finset.card_filter_le _ _).trans
    rw [Finset.card_product, ← pow_two]
    gcongr
  have hm : (marks c H).card ≤ m := by
    refine (marks_card c H).trans ?_
    rw [← meetingPairs_eq]
    dsimp [m]
    gcongr
  have hx : (columns c H).card ≤ x := by
    unfold columns
    apply (Finset.card_insert_le _ _).trans
    apply Nat.succ_le_succ
    apply (Finset.card_insert_le _ _).trans
    exact Nat.succ_le_succ (Finset.card_image_le.trans hm)
  have hw : (walls c H).card ≤ w := (walls_card c H).trans (by dsimp [w]; gcongr)
  have hb : (breaks c H).card ≤ b := (breaks_card c H).trans (by dsimp [b]; gcongr)
  have hf : (∑ z ∈ columns c H, columnScan (tokens c H).card (levels c H z).card) ≤
      x * columnScan n n := by
    calc
      _ ≤ ∑ _z ∈ columns c H, columnScan n n := by
        apply Finset.sum_le_sum
        intro z _
        have hy : (levels c H z).card ≤ n :=
          Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans hn)
        unfold columnScan
        gcongr
      _ = (columns c H).card * columnScan n n := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ hx
  change (1 + scanTotal H.card (tokens c H).card (meetingPairs c H).card
    (marks c H).card (columns c H).card (walls c H).card (breaks c H).card
    (∑ z ∈ columns c H, columnScan (tokens c H).card (levels c H z).card)) ^ 2 ≤
      (1 + scanTotal t n (t ^ 2) m x w b (x * columnScan n n)) ^ 2
  unfold scanTotal
  dsimp only
  gcongr

end
end Lumii.PlaneCut.Wall
