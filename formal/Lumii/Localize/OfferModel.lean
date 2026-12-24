import Lumii.Reduction.Schedule

namespace Lumii.Localize.Profile

open Lumii.Reduction Lumii.SphereChart
open scoped InnerProductSpace

variable {ι X Y : Type} [Fintype ι]

def Crossing (C : Chart ι X) (x : Plane) : Prop :=
  ∃ i j, (C.center i, C.sq i) ≠ (C.center j, C.sq j) ∧
    ‖x - C.center i‖ ^ 2 = C.sq i ∧ ‖x - C.center j‖ ^ 2 = C.sq j

def Seen (need : Bool) (w : ι → ℝ) : Search ι X → X × ℝ → Prop
  | .probe x P, u => u = (x, sumAt P w)
  | .planar C, u => ∃ x, (need = true → Crossing C x) ∧ u = (C.put x, C.score w x)
  | .loop first order body, u => Seen need w first u ∨ ∃ i ∈ order, Seen need w (body i) u

def Complete (P : Search ι X) (w : ι → ℝ) (valid : X → Prop) (score cost : X → ℝ) : Prop :=
  (∀ u, Seen false w P u → valid u.1 ∧ u.2 ≤ score u.1) ∧
    ∀ x, valid x → ∃ u, Seen true w P u ∧ score x ≤ u.2 ∧ cost u.1 ≤ cost x

theorem seen_map (g : X → Y) (need : Bool) (w : ι → ℝ) (P : Search ι X) (u : Y × ℝ) :
    Seen need w (P.map g) u ↔ ∃ v, Seen need w P v ∧ u = retag g v := by
  induction P with
  | probe x hit =>
    simp only [Search.map, Seen]
    constructor
    · intro h
      exact ⟨(x, sumAt hit w), rfl, h⟩
    · rintro ⟨_, rfl, h⟩
      exact h
  | planar C =>
    simp only [Search.map, Seen]
    constructor
    · rintro ⟨x, hx, hu⟩
      exact ⟨(C.put x, C.score w x), ⟨x, hx, rfl⟩, hu⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, hu⟩
      exact ⟨x, hx, hu⟩
  | loop first order body hf hb =>
    simp only [Search.map, Seen, hf, hb]
    constructor
    · rintro (⟨v, hv, hu⟩ | ⟨i, hi, v, hv, hu⟩)
      · exact ⟨v, Or.inl hv, hu⟩
      · exact ⟨v, Or.inr ⟨i, hi, hv⟩, hu⟩
    · rintro ⟨v, (hv | ⟨i, hi, hv⟩), hu⟩
      · exact Or.inl ⟨v, hv, hu⟩
      · exact Or.inr ⟨i, hi, v, hv, hu⟩

theorem seen_nonneg {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) {P : Search ι X}
    {need : Bool} {u : X × ℝ} (hu : Seen need w P u) : 0 ≤ u.2 := by
  classical
  have hsum (Q : ι → Prop) : 0 ≤ sumAt Q w := by
    unfold sumAt select
    exact Finset.sum_nonneg fun i _ => ite_nonneg (hw i) le_rfl
  induction P generalizing u with
  | probe x hit =>
    rw [Seen] at hu
    rw [hu]
    exact hsum hit
  | planar C =>
    rw [Seen] at hu
    obtain ⟨x, _, rfl⟩ := hu
    refine add_nonneg (hsum C.full) ?_
    unfold Lumii.CapTransfer.circleScore
    exact Finset.sum_nonneg fun i _ =>
      add_nonneg (ite_nonneg (C.nonneg hw i).1 le_rfl) (ite_nonneg (C.nonneg hw i).2 le_rfl)
  | loop first order body hf hb =>
    rw [Seen] at hu
    rcases hu with hu | ⟨i, _, hu⟩
    · exact hf hu
    · exact hb i hu

theorem caps_mono {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {a : ι → E} {b w : ι → ℝ} {x y : E} (hw : ∀ i, 0 ≤ w i)
    (h : ∀ i, b i ≤ ⟪a i, x⟫_ℝ → b i ≤ ⟪a i, y⟫_ℝ) :
    caps a b w x ≤ caps a b w y := by
  unfold caps
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases hi : b i ≤ ⟪a i, x⟫_ℝ
  · rw [ite_eq_left hi, ite_eq_left (h i hi)]
  · rw [ite_eq_right hi]
    exact ite_nonneg (hw i) le_rfl

theorem balls_mono {E : Type} [MetricSpace E] {p : ι → E} {r w : ι → ℝ}
    {s : ι → Bool} {x y : E} (hw : ∀ i, 0 ≤ w i)
    (h : ∀ i, ballHit (p i) (r i) (s i) x → ballHit (p i) (r i) (s i) y) :
    balls p r s w x ≤ balls p r s w y := by
  classical
  unfold balls
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases hi : ballHit (p i) (r i) (s i) x
  · rw [ite_eq_left hi, ite_eq_left (h i hi)]
  · rw [ite_eq_right hi]
    exact ite_nonneg (hw i) le_rfl

end Lumii.Localize.Profile
