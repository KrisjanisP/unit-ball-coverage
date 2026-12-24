import Lumii.PlanarCandidates
import Lumii.BallSections

/-!
Weighted transfer between closed caps on the unit two-sphere and
weighted planar circles with closed disk and exterior sides.
-/

open scoped InnerProductSpace
open Lumii.SphereChart Lumii.SphereDepth Lumii.PlanarCandidates

namespace Lumii.CapTransfer

noncomputable section

/-- Total weight of all closed caps containing `u`. -/
noncomputable def capWeight {ι : Type} [Fintype ι]
    (a : ι → Space) (b w : ι → ℝ) (u : Space) : ℝ := by
  classical
  exact ∑ i, if b i ≤ ⟪a i, u⟫_ℝ then w i else 0

/-- Weighted planar circle depth with independent closed sides. -/
noncomputable def circleScore {ι : Type} [Fintype ι]
    (center : ι → Plane) (q inside outside : ι → ℝ) (x : Plane) : ℝ := by
  classical
  exact ∑ i, ((if ‖x - center i‖ ^ 2 ≤ q i then inside i else 0) +
    (if q i ≤ ‖x - center i‖ ^ 2 then outside i else 0))

/-- An exact planar solver works for every finite indexed circle family. -/
def ExactOnWeightedCircles
    (solve : {ι : Type} → [Fintype ι] → (ι → Plane) → (ι → ℝ) → (ι → ℝ) → (ι → ℝ) → Plane) :
    Prop :=
  ∀ {ι : Type} [Fintype ι] (center : ι → Plane) (q inside outside : ι → ℝ),
    (∀ i, 0 < q i) →
    (∀ i, 0 ≤ inside i ∧ 0 ≤ outside i) →
    ∀ x : Plane, circleScore center q inside outside x ≤
      circleScore center q inside outside (solve center q inside outside)

/-- An exact cap solver works for every finite indexed weighted cap family. -/
def ExactOnWeightedCaps
    (solve : {ι : Type} → [Fintype ι] → (ι → Space) → (ι → ℝ) → (ι → ℝ) → Space) : Prop :=
  ∀ {ι : Type} [Fintype ι] (a : ι → Space) (b w : ι → ℝ),
    (∀ i, 0 ≤ w i) →
    ‖solve a b w‖ = 1 ∧
      ∀ u : Space, ‖u‖ = 1 → capWeight a b w u ≤ capWeight a b w (solve a b w)

/-! ### From a planar circle to two spherical caps -/

def diskNormal (c : Plane) (q : ℝ) : Space :=
  WithLp.toLp 2 ![2 * c 0, 2 * c 1, ‖c‖ ^ 2 - q - 1]

def diskThreshold (c : Plane) (q : ℝ) : ℝ :=
  1 + (‖c‖ ^ 2 - q)

def exteriorNormal (c : Plane) (q : ℝ) : Space :=
  WithLp.toLp 2 ![-2 * c 0, -2 * c 1, 1 - (‖c‖ ^ 2 - q)]

def exteriorThreshold (c : Plane) (q : ℝ) : ℝ :=
  -(1 + (‖c‖ ^ 2 - q))

lemma quadratic_disk (c : Plane) (q : ℝ) (x : Plane) :
    quadratic (diskNormal c q) (diskThreshold c q) x =
      2 * (q - ‖x - c‖ ^ 2) := by
  simp [quadratic, diskNormal, diskThreshold, norm_sq_plane, PiLp.sub_apply]
  ring

lemma quadratic_exterior (c : Plane) (q : ℝ) (x : Plane) :
    quadratic (exteriorNormal c q) (exteriorThreshold c q) x =
      2 * (‖x - c‖ ^ 2 - q) := by
  simp [quadratic, exteriorNormal, exteriorThreshold, norm_sq_plane, PiLp.sub_apply]
  ring

lemma disk_cap_iff (c : Plane) (q : ℝ) (x : Plane) :
    diskThreshold c q ≤ ⟪diskNormal c q, lift x⟫_ℝ ↔ ‖x - c‖ ^ 2 ≤ q := by
  rw [cap_lift_iff_quadratic]
  change 0 ≤ quadratic (diskNormal c q) (diskThreshold c q) x ↔ _
  rw [quadratic_disk]
  constructor <;> intro h <;> linarith

lemma exterior_cap_iff (c : Plane) (q : ℝ) (x : Plane) :
    exteriorThreshold c q ≤ ⟪exteriorNormal c q, lift x⟫_ℝ ↔ q ≤ ‖x - c‖ ^ 2 := by
  rw [cap_lift_iff_quadratic]
  change 0 ≤ quadratic (exteriorNormal c q) (exteriorThreshold c q) x ↔ _
  rw [quadratic_exterior]
  constructor <;> intro h <;> linarith

def planarCapNormal {ι : Type} [Fintype ι] (center : ι → Plane) (q : ι → ℝ)
    (_inside _outside : ι → ℝ) (p : ι × Bool) : Space :=
  if p.2 then exteriorNormal (center p.1) (q p.1)
  else diskNormal (center p.1) (q p.1)

def planarCapThreshold {ι : Type} [Fintype ι] (center : ι → Plane) (q : ι → ℝ)
    (_inside _outside : ι → ℝ) (p : ι × Bool) : ℝ :=
  if p.2 then exteriorThreshold (center p.1) (q p.1)
  else diskThreshold (center p.1) (q p.1)

def planarCapWeight {ι : Type} [Fintype ι] (_center : ι → Plane) (_q : ι → ℝ)
    (inside outside : ι → ℝ) (p : ι × Bool) : ℝ :=
  if p.2 then outside p.1 else inside p.1

lemma capWeight_planarCaps_lift {ι : Type} [Fintype ι] (center : ι → Plane)
    (q inside outside : ι → ℝ) (x : Plane) :
    capWeight (planarCapNormal center q inside outside)
        (planarCapThreshold center q inside outside)
        (planarCapWeight center q inside outside) (lift x) =
      circleScore center q inside outside x := by
  classical
  unfold capWeight circleScore
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, planarCapThreshold, planarCapNormal, planarCapWeight,
    ↓reduceIte, Bool.false_eq_true]
  apply Finset.sum_congr rfl
  intro k hk
  rw [add_comm]
  simp only [disk_cap_iff, exterior_cap_iff]

lemma planarCapWeight_nonneg {ι : Type} [Fintype ι] (center : ι → Plane)
    (q inside outside : ι → ℝ)
    (hn : ∀ i, 0 ≤ inside i ∧ 0 ≤ outside i) (p : ι × Bool) :
    0 ≤ planarCapWeight center q inside outside p := by
  by_cases h : p.2 <;> simp [planarCapWeight, h, (hn p.1).1, (hn p.1).2]

lemma capWeight_planarCaps_north {ι : Type} [Fintype ι] (center : ι → Plane)
    (q inside outside : ι → ℝ) :
    capWeight (planarCapNormal center q inside outside)
        (planarCapThreshold center q inside outside)
        (planarCapWeight center q inside outside) north =
      ∑ k, outside k := by
  classical
  unfold capWeight
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, planarCapThreshold, planarCapNormal, planarCapWeight,
    ↓reduceIte, Bool.false_eq_true]
  apply Finset.sum_congr rfl
  intro k hk
  have he : exteriorThreshold (center k) (q k) ≤
      ⟪exteriorNormal (center k) (q k), north⟫_ℝ := by
    rw [inner_north]
    simp [exteriorThreshold, exteriorNormal]
    linarith
  have hd : ¬ diskThreshold (center k) (q k) ≤
      ⟪diskNormal (center k) (q k), north⟫_ℝ := by
    rw [inner_north]
    simp [diskThreshold, diskNormal]
    linarith
  simp [he, hd]

noncomputable def farRight {ι : Type} [Fintype ι] (center : ι → Plane) (q : ι → ℝ) : Plane :=
  let X := 1 + ∑ k, (|center k 0| + |q k| + 1)
  WithLp.toLp 2 ![X, 0]

lemma norm_sq_farRight_gt {ι : Type} [Fintype ι] (center : ι → Plane) (q : ι → ℝ)
    (hpos : ∀ k, 0 < q k) (k : ι) :
    q k < ‖farRight center q - center k‖ ^ 2 := by
  classical
  let X := 1 + ∑ j, (|center j 0| + |q j| + 1)
  have hnonneg : ∀ j, 0 ≤ |center j 0| + |q j| + 1 := by
    intro j
    positivity
  have hle : |center k 0| + |q k| + 1 ≤ ∑ j, (|center j 0| + |q j| + 1) := by
    simpa using Finset.single_le_sum (s := Finset.univ) (fun j _ => hnonneg j)
      (Finset.mem_univ k)
  have hqpos : 0 < q k := hpos k
  have hXge : |center k 0| + q k + 2 ≤ X := by
    have hkabs : q k ≤ |q k| := le_abs_self (q k)
    dsimp only [X]
    linarith
  have hXc : q k + 2 ≤ X - center k 0 := by
    have hc : center k 0 ≤ |center k 0| := le_abs_self (center k 0)
    linarith
  have hgt : q k + 1 < X - center k 0 := by linarith
  have hsq : (X - center k 0) ^ 2 > q k := by
    have hsumpos : 0 < (X - center k 0) + (q k + 1) := by linarith
    have hdiffpos : 0 < (X - center k 0) - (q k + 1) := by linarith
    have hprod : 0 < ((X - center k 0) - (q k + 1)) *
        ((X - center k 0) + (q k + 1)) := mul_pos hdiffpos hsumpos
    have h1 : (q k + 1) ^ 2 < (X - center k 0) ^ 2 := by nlinarith [hprod]
    have hq_lt : q k < (q k + 1) ^ 2 := by nlinarith [hqpos]
    linarith
  have hnorm : ‖farRight center q - center k‖ ^ 2 =
      (X - center k 0) ^ 2 + center k 1 ^ 2 := by
    rw [norm_sq_plane]
    dsimp only [farRight, X]
    simp [PiLp.sub_apply]
  rw [hnorm]
  nlinarith [sq_nonneg (center k 1)]

lemma circleScore_farRight {ι : Type} [Fintype ι] (center : ι → Plane)
    (q inside outside : ι → ℝ) (hpos : ∀ k, 0 < q k) :
    circleScore center q inside outside (farRight center q) = ∑ k, outside k := by
  classical
  unfold circleScore
  apply Finset.sum_congr rfl
  intro k hk
  have hgt := norm_sq_farRight_gt center q hpos k
  have hin : ¬ ‖farRight center q - center k‖ ^ 2 ≤ q k := by linarith
  have hout : q k ≤ ‖farRight center q - center k‖ ^ 2 := by linarith
  simp [hin, hout]

noncomputable def planarPointOfCap {ι : Type} [Fintype ι]
    (center : ι → Plane) (q : ι → ℝ) (u : Space) : Plane :=
  if u = north then farRight center q else project u

lemma circleScore_planarPointOfCap {ι : Type} [Fintype ι]
    (center : ι → Plane) (q inside outside : ι → ℝ) (hpos : ∀ k, 0 < q k)
    {u : Space} (hu : ‖u‖ = 1) :
    circleScore center q inside outside (planarPointOfCap center q u) =
      capWeight (planarCapNormal center q inside outside)
        (planarCapThreshold center q inside outside)
        (planarCapWeight center q inside outside) u := by
  classical
  by_cases hn : u = north
  · subst hn
    simp only [planarPointOfCap, ↓reduceIte]
    rw [circleScore_farRight center q inside outside hpos,
      capWeight_planarCaps_north]
  · simp only [planarPointOfCap, hn, ↓reduceIte]
    rw [← lift_project hu hn, capWeight_planarCaps_lift, lift_project hu hn]

/-- Any unit-vector maximizer of the cap instance made from a planar family
maps back to a planar maximizer. -/
theorem planar_max_of_cap_max {ι : Type} [Fintype ι]
    (center : ι → Plane) (q inside outside : ι → ℝ) (hpos : ∀ k, 0 < q k)
    {u : Space} (hu : ‖u‖ = 1)
    (hmax : ∀ v, ‖v‖ = 1 →
      capWeight (planarCapNormal center q inside outside)
          (planarCapThreshold center q inside outside)
          (planarCapWeight center q inside outside) v ≤
        capWeight (planarCapNormal center q inside outside)
          (planarCapThreshold center q inside outside)
          (planarCapWeight center q inside outside) u) :
    ∀ x : Plane, circleScore center q inside outside x ≤
      circleScore center q inside outside (planarPointOfCap center q u) := by
  intro x
  rw [circleScore_planarPointOfCap center q inside outside hpos hu]
  calc
    circleScore center q inside outside x =
        capWeight (planarCapNormal center q inside outside)
          (planarCapThreshold center q inside outside)
          (planarCapWeight center q inside outside) (lift x) :=
      (capWeight_planarCaps_lift center q inside outside x).symm
    _ ≤ _ := hmax (lift x) (norm_lift x)

theorem planar_solver_from_cap_solver
    (solveCap : {ι : Type} → [Fintype ι] → (ι → Space) → (ι → ℝ) → (ι → ℝ) → Space)
    (hcap : ExactOnWeightedCaps solveCap) :
    ExactOnWeightedCircles
      (fun center q inside outside =>
        planarPointOfCap center q
          (solveCap (planarCapNormal center q inside outside)
            (planarCapThreshold center q inside outside)
            (planarCapWeight center q inside outside))) := by
  intro ι _ center q inside outside hpos hn x
  let a := planarCapNormal center q inside outside
  let b := planarCapThreshold center q inside outside
  let w := planarCapWeight center q inside outside
  have hw : ∀ p, 0 ≤ w p := planarCapWeight_nonneg center q inside outside hn
  obtain ⟨hunit, hmax⟩ := hcap a b w hw
  exact planar_max_of_cap_max center q inside outside hpos hunit hmax x

/-! ### Forward reduction: caps to two planar calls -/

lemma capWeight_frame (e : Space ≃ₗᵢ[ℝ] Space) {ι : Type} [Fintype ι] (a : ι → Space)
    (b w : ι → ℝ) (u : Space) :
    capWeight (fun i => e (a i)) b w (e u) = capWeight a b w u := by
  classical
  unfold capWeight
  apply Finset.sum_congr rfl
  intro i _
  rw [e.inner_map_map]

lemma capWeight_nonneg {ι : Type} [Fintype ι] (a : ι → Space) (b w : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (u : Space) : 0 ≤ capWeight a b w u := by
  classical
  unfold capWeight
  apply Finset.sum_nonneg
  intro i _
  split_ifs
  · exact hw i
  · exact le_rfl

private lemma inner_bounds_cap {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a u : E) (hu : ‖u‖ = 1) :
    -‖a‖ ≤ ⟪a, u⟫_ℝ ∧ ⟪a, u⟫_ℝ ≤ ‖a‖ := by
  have hl := real_inner_le_norm (-a) u
  rw [inner_neg_left, norm_neg, hu, mul_one] at hl
  exact ⟨by linarith, by simpa [hu] using real_inner_le_norm a u⟩

abbrev IsFull {ι : Type} (a : ι → Space) (b : ι → ℝ) (i : ι) : Prop :=
  b i ≤ -‖a i‖

abbrev IsRegular {ι : Type} (a : ι → Space) (b : ι → ℝ) (i : ι) : Prop :=
  |b i| < ‖a i‖

abbrev IsSingleton {ι : Type} (a : ι → Space) (b : ι → ℝ) (i : ι) : Prop :=
  a i ≠ 0 ∧ b i = ‖a i‖

lemma full_covered {ι : Type} (a : ι → Space) (b : ι → ℝ) {i : ι} {u : Space}
    (hu : ‖u‖ = 1) (hf : IsFull a b i) : b i ≤ ⟪a i, u⟫_ℝ := by
  have h := (inner_bounds_cap (a i) u hu).1
  exact hf.trans h

private lemma not_regular_of_full {ι : Type} (a : ι → Space) (b : ι → ℝ) {i : ι}
    (hf : IsFull a b i) : ¬ IsRegular a b i := by
  intro hr
  have h := (abs_lt.mp hr).1
  unfold IsFull at hf
  linarith

private lemma not_singleton_of_full {ι : Type} (a : ι → Space) (b : ι → ℝ) {i : ι}
    (hf : IsFull a b i) : ¬ IsSingleton a b i := by
  rintro ⟨ha, hb⟩
  have hpos : 0 < ‖a i‖ := norm_pos_iff.mpr ha
  unfold IsFull at hf
  linarith

private lemma not_full_of_regular {ι : Type} (a : ι → Space) (b : ι → ℝ) {i : ι}
    (hr : IsRegular a b i) : ¬ IsFull a b i := by
  intro hf
  have h := (abs_lt.mp hr).1
  unfold IsFull at hf
  linarith

private lemma not_singleton_of_regular {ι : Type} (a : ι → Space) (b : ι → ℝ) {i : ι}
    (hr : IsRegular a b i) : ¬ IsSingleton a b i := by
  rintro ⟨ha, hb⟩
  have h := (abs_lt.mp hr).2
  linarith

private lemma not_full_of_singleton {ι : Type} (a : ι → Space) (b : ι → ℝ) {i : ι}
    (hs : IsSingleton a b i) : ¬ IsFull a b i := by
  rintro hf
  obtain ⟨ha, hb⟩ := hs
  have hpos : 0 < ‖a i‖ := norm_pos_iff.mpr ha
  unfold IsFull at hf
  linarith

private lemma not_regular_of_singleton {ι : Type} (a : ι → Space) (b : ι → ℝ) {i : ι}
    (hs : IsSingleton a b i) : ¬ IsRegular a b i := by
  intro hr
  obtain ⟨ha, hb⟩ := hs
  have h := (abs_lt.mp hr).2
  linarith

/-- Weighted cap score splits into the full, regular and singleton parts. -/
lemma capWeight_decomp {ι : Type} [Fintype ι] (a : ι → Space) (b w : ι → ℝ)
    {u : Space} (hu : ‖u‖ = 1) :
    capWeight a b w u =
      (∑ i, if IsFull a b i then w i else 0) +
      (∑ i, if IsRegular a b i ∧ b i ≤ ⟪a i, u⟫_ℝ then w i else 0) +
      (∑ i, if IsSingleton a b i ∧ u = tip (a i) then w i else 0) := by
  classical
  have hterm (i : ι) :
      (if b i ≤ ⟪a i, u⟫_ℝ then w i else 0) =
        (if IsFull a b i then w i else 0) +
        (if IsRegular a b i ∧ b i ≤ ⟪a i, u⟫_ℝ then w i else 0) +
        (if IsSingleton a b i ∧ u = tip (a i) then w i else 0) := by
    by_cases hc : b i ≤ ⟪a i, u⟫_ℝ
    · rcases (cap_iff_cases (a i) (b i) hu).mp hc with hf | ⟨hr, _⟩ | ⟨ha, hb, ht⟩
      · have hr' := not_regular_of_full a b hf
        have hs' := not_singleton_of_full a b hf
        have hreg : ¬ (IsRegular a b i ∧ b i ≤ ⟪a i, u⟫_ℝ) := fun h => hr' h.1
        have hsing : ¬ (IsSingleton a b i ∧ u = tip (a i)) := fun h => hs' h.1
        rw [ite_eq_left hc, ite_eq_left hf, ite_eq_right hreg, ite_eq_right hsing]
        ring
      · have hf' := not_full_of_regular a b hr
        have hs' := not_singleton_of_regular a b hr
        have hreg : IsRegular a b i ∧ b i ≤ ⟪a i, u⟫_ℝ := ⟨hr, hc⟩
        have hsing : ¬ (IsSingleton a b i ∧ u = tip (a i)) := fun h => hs' h.1
        rw [ite_eq_left hc, ite_eq_right hf', ite_eq_left hreg, ite_eq_right hsing]
        ring
      · have hf' := not_full_of_singleton a b ⟨ha, hb⟩
        have hr' := not_regular_of_singleton a b ⟨ha, hb⟩
        have hreg : ¬ (IsRegular a b i ∧ b i ≤ ⟪a i, u⟫_ℝ) := fun h => hr' h.1
        have hsing : IsSingleton a b i ∧ u = tip (a i) := ⟨⟨ha, hb⟩, ht⟩
        rw [ite_eq_left hc, ite_eq_right hf', ite_eq_right hreg, ite_eq_left hsing]
        ring
    · have hnf : ¬ IsFull a b i := fun hf => hc (full_covered a b hu hf)
      have hreg : ¬ (IsRegular a b i ∧ b i ≤ ⟪a i, u⟫_ℝ) := fun h => hc h.2
      have hsing : ¬ (IsSingleton a b i ∧ u = tip (a i)) := by
        rintro ⟨hs, rfl⟩
        obtain ⟨ha, hb⟩ := hs
        have hcov : b i ≤ ⟪a i, tip (a i)⟫_ℝ := by
          rw [hb]
          exact (singleton_cap_iff ha hu).mpr rfl
        exact hc hcov
      rw [ite_eq_right hc, ite_eq_right hnf, ite_eq_right hreg, ite_eq_right hsing]
      ring
  unfold capWeight
  calc
    (∑ i, if b i ≤ ⟪a i, u⟫_ℝ then w i else 0) =
        ∑ i, ((if IsFull a b i then w i else 0) +
          (if IsRegular a b i ∧ b i ≤ ⟪a i, u⟫_ℝ then w i else 0) +
          (if IsSingleton a b i ∧ u = tip (a i) then w i else 0)) := by
      apply Finset.sum_congr rfl
      intro i _
      exact hterm i
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib]

/-! #### The first planar call: regular caps -/

noncomputable def fullWeight {ι : Type} [Fintype ι] (a : ι → Space) (b w : ι → ℝ) : ℝ := by
  classical
  exact ∑ i, if IsFull a b i then w i else 0

noncomputable def regularSideWeight {ι : Type} [Fintype ι] (a : ι → Space)
    (b w : ι → ℝ) (x : Plane) : ℝ := by
  classical
  exact ∑ i, if IsRegular a b i ∧ side (a i) (b i) x then w i else 0

noncomputable def singletonLiftWeight {ι : Type} [Fintype ι] (a : ι → Space)
    (b w : ι → ℝ) (x : Plane) : ℝ := by
  classical
  exact ∑ i, if IsSingleton a b i ∧ lift x = tip (a i) then w i else 0

noncomputable def regCenter {ι : Type} (a : ι → Space) (b : ι → ℝ) (i : ι) : Plane :=
  circleCenter (a i) (b i)

noncomputable def regRadiusSq {ι : Type} (a : ι → Space) (b : ι → ℝ) (i : ι) : ℝ :=
  radiusSq (a i) (b i)

noncomputable def regInside {ι : Type} (a : ι → Space) (b w : ι → ℝ) (i : ι) : ℝ :=
  if (a i) 2 < b i then w i else 0

noncomputable def regOutside {ι : Type} (a : ι → Space) (b w : ι → ℝ) (i : ι) : ℝ :=
  if (a i) 2 < b i then 0 else w i

lemma circleScore_reg_eq_side {ι : Type} [Fintype ι] (a : ι → Space) (b w : ι → ℝ)
    (x : Plane) :
    circleScore (fun i : {i : ι // IsRegular a b i} => regCenter a b i.1)
        (fun i : {i : ι // IsRegular a b i} => regRadiusSq a b i.1)
        (fun i : {i : ι // IsRegular a b i} => regInside a b w i.1)
        (fun i : {i : ι // IsRegular a b i} => regOutside a b w i.1) x =
      regularSideWeight a b w x := by
  classical
  unfold circleScore regularSideWeight
  let F (i : ι) : ℝ :=
    (if ‖x - regCenter a b i‖ ^ 2 ≤ regRadiusSq a b i then regInside a b w i else 0) +
    (if regRadiusSq a b i ≤ ‖x - regCenter a b i‖ ^ 2 then regOutside a b w i else 0)
  change (∑ i : {i : ι // IsRegular a b i}, F i.1) = _
  have h1 : (∑ i : {i : ι // IsRegular a b i}, F i.1) =
      ∑ i, if IsRegular a b i then F i else 0 := by
    rw [← Finset.sum_filter]
    exact (Finset.sum_subtype (Finset.univ.filter (IsRegular a b))
      (fun i => by simp) F).symm
  rw [h1]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hr : IsRegular a b i
  · have hF : F i = (if side (a i) (b i) x then w i else 0) := by
      by_cases hlt : (a i) 2 < b i
      · simp [F, regCenter, regRadiusSq, regInside, regOutside, side, hlt]
      · simp [F, regCenter, regRadiusSq, regInside, regOutside, side, hlt]
    rw [ite_eq_left hr]
    simp only [hr, true_and]
    exact hF
  · have hconj : ¬ (IsRegular a b i ∧ side (a i) (b i) x) := fun h => hr h.1
    rw [ite_eq_right hr, ite_eq_right hconj]

lemma regularCovered_lift_eq {ι : Type} [Fintype ι] (a : ι → Space) (b w : ι → ℝ)
    (hoff : ∀ i, IsRegular a b i → (a i) 2 ≠ b i) (x : Plane) :
    (∑ i, if IsRegular a b i ∧ b i ≤ ⟪a i, lift x⟫_ℝ then w i else 0) =
      regularSideWeight a b w x := by
  classical
  unfold regularSideWeight
  apply Finset.sum_congr rfl
  intro i _
  by_cases hr : IsRegular a b i
  · have hside := cap_lift_iff_side (a i) (b i) (hoff i hr) x
    by_cases hs : side (a i) (b i) x
    · have hc : b i ≤ ⟪a i, lift x⟫_ℝ := hside.mpr hs
      simp [hr, hs, hc]
    · have hc : ¬ b i ≤ ⟪a i, lift x⟫_ℝ := fun h => hs (hside.mp h)
      simp [hr, hs, hc]
  · simp [hr]

lemma capWeight_lift_ge {ι : Type} [Fintype ι] (a : ι → Space) (b w : ι → ℝ)
    (hoff : ∀ i, IsRegular a b i → (a i) 2 ≠ b i) (hw : ∀ i, 0 ≤ w i) (x : Plane) :
    fullWeight a b w + regularSideWeight a b w x ≤ capWeight a b w (lift x) := by
  classical
  rw [capWeight_decomp a b w (norm_lift x), regularCovered_lift_eq a b w hoff x]
  unfold fullWeight
  have hsing : 0 ≤ ∑ i, if IsSingleton a b i ∧ lift x = tip (a i) then w i else 0 := by
    apply Finset.sum_nonneg
    intro i _
    split_ifs
    · exact hw i
    · exact le_rfl
  linarith

noncomputable def firstPlanar
    (solve : {ι : Type} → [Fintype ι] → (ι → Plane) → (ι → ℝ) → (ι → ℝ) → (ι → ℝ) → Plane)
    {ι : Type} [Fintype ι] (a : ι → Space) (b w : ι → ℝ) : Plane := by
  classical
  exact if _h : Nonempty {i : ι // IsRegular a b i} then
    solve (fun i : {i : ι // IsRegular a b i} => regCenter a b i.1)
      (fun i : {i : ι // IsRegular a b i} => regRadiusSq a b i.1)
      (fun i : {i : ι // IsRegular a b i} => regInside a b w i.1)
      (fun i : {i : ι // IsRegular a b i} => regOutside a b w i.1)
  else 0

lemma firstPlanar_max
    {solve : {ι : Type} → [Fintype ι] → (ι → Plane) → (ι → ℝ) → (ι → ℝ) → (ι → ℝ) → Plane}
    (hsolve : ExactOnWeightedCircles solve) {ι : Type} [Fintype ι]
    (a : ι → Space) (b w : ι → ℝ)
    (hoff : ∀ i, IsRegular a b i → (a i) 2 ≠ b i) (hw : ∀ i, 0 ≤ w i) (x : Plane) :
    regularSideWeight a b w x ≤ regularSideWeight a b w (firstPlanar solve a b w) := by
  classical
  have hpos : ∀ i : {i : ι // IsRegular a b i}, 0 < regRadiusSq a b i.1 := fun i =>
    radiusSq_pos (a i.1) (b i.1) i.2 (hoff i.1 i.2)
  have hn : ∀ i : {i : ι // IsRegular a b i},
      0 ≤ regInside a b w i.1 ∧ 0 ≤ regOutside a b w i.1 := by
    intro i
    by_cases hlt : (a i.1) 2 < b i.1
    · simp [regInside, regOutside, hlt, hw i.1]
    · simp [regInside, regOutside, hlt, hw i.1]
  have hscore := hsolve
    (fun i : {i : ι // IsRegular a b i} => regCenter a b i.1)
    (fun i : {i : ι // IsRegular a b i} => regRadiusSq a b i.1)
    (fun i : {i : ι // IsRegular a b i} => regInside a b w i.1)
    (fun i : {i : ι // IsRegular a b i} => regOutside a b w i.1) hpos hn x
  by_cases h : Nonempty {i : ι // IsRegular a b i}
  · have hfp : firstPlanar solve a b w =
        solve (fun i : {i : ι // IsRegular a b i} => regCenter a b i.1)
          (fun i : {i : ι // IsRegular a b i} => regRadiusSq a b i.1)
          (fun i : {i : ι // IsRegular a b i} => regInside a b w i.1)
          (fun i : {i : ι // IsRegular a b i} => regOutside a b w i.1) := by
      unfold firstPlanar
      rw [dite_eq_left h]
    rw [hfp, ← circleScore_reg_eq_side a b w x, ← circleScore_reg_eq_side a b w]
    exact hscore
  · have _empty : IsEmpty {i : ι // IsRegular a b i} := not_nonempty_iff.mp h
    have hfp : firstPlanar solve a b w = 0 := by
      unfold firstPlanar
      rw [dite_eq_right h]
    rw [hfp, ← circleScore_reg_eq_side a b w x, ← circleScore_reg_eq_side a b w]
    unfold circleScore
    simp

/-! #### Geometry of the touching-disk gadget -/

def moveX (t : Plane) (d : ℝ) : Plane :=
  WithLp.toLp 2 ![t 0 + d, t 1]

lemma norm_sq_sub_moveX (x t : Plane) (d : ℝ) :
    ‖x - moveX t d‖ ^ 2 = (x 0 - t 0 - d) ^ 2 + (x 1 - t 1) ^ 2 := by
  rw [norm_sq_plane]
  simp [moveX, PiLp.sub_apply]
  ring

lemma norm_sq_sub_moveX_self (t : Plane) (d : ℝ) :
    ‖t - moveX t d‖ ^ 2 = d ^ 2 := by
  rw [norm_sq_sub_moveX]
  ring

lemma eq_of_mem_both_moveX (t x : Plane) {r : ℝ}
    (h1 : ‖x - moveX t r‖ ^ 2 ≤ r ^ 2) (h2 : ‖x - moveX t (-r)‖ ^ 2 ≤ r ^ 2) :
    x = t := by
  rw [norm_sq_sub_moveX] at h1 h2
  have h0 : (x 0 - t 0) ^ 2 + (x 1 - t 1) ^ 2 ≤ 0 := by nlinarith [h1, h2]
  have hx0 : x 0 = t 0 := by nlinarith [sq_nonneg (x 0 - t 0), sq_nonneg (x 1 - t 1)]
  have hx1 : x 1 = t 1 := by nlinarith [sq_nonneg (x 0 - t 0), sq_nonneg (x 1 - t 1)]
  ext i
  fin_cases i <;> simp [hx0, hx1]

lemma dist_le_two_mul_of_mem_moveX (t x : Plane) {d r : ℝ}
    (hd : d ^ 2 = r ^ 2) (hr : 0 ≤ r)
    (h : ‖x - moveX t d‖ ^ 2 ≤ r ^ 2) : dist x t ≤ 2 * r := by
  have hle : ‖x - moveX t d‖ ≤ r :=
    (sq_le_sq₀ (norm_nonneg _) hr).mp h
  have hle' : dist x (moveX t d) ≤ r := by
    rw [dist_eq_norm]
    exact hle
  have hsq : ‖moveX t d - t‖ ^ 2 = r ^ 2 := by
    rw [norm_sub_rev, norm_sq_sub_moveX_self, hd]
  have hcenter : dist (moveX t d) t = r := by
    rw [dist_eq_norm]
    exact le_antisymm ((sq_le_sq₀ (norm_nonneg _) hr).mp hsq.le)
      ((sq_le_sq₀ hr (norm_nonneg _)).mp hsq.symm.le)
  calc
    dist x t ≤ dist x (moveX t d) + dist (moveX t d) t := dist_triangle _ _ _
    _ ≤ r + r := add_le_add hle' hcenter.le
    _ = 2 * r := by ring

lemma exists_tipRadius (T : Finset Plane) :
    ∃ r : ℝ, 0 < r ∧ ∀ t ∈ T, ∀ t' ∈ T, t ≠ t' → 4 * r < dist t t' := by
  classical
  by_cases hcard : T.card ≤ 1
  · refine ⟨1, by norm_num, ?_⟩
    intro t ht t' ht' hne
    exact (hne (Finset.card_le_one.mp hcard t ht t' ht')).elim
  · have hgt : 1 < T.card := lt_of_not_ge hcard
    obtain ⟨a0, ha0, b0, hb0, hne0⟩ := Finset.one_lt_card.mp hgt
    let D : Finset ℝ := T.offDiag.image (fun p => dist p.1 p.2)
    have hDne : D.Nonempty :=
      ⟨dist a0 b0, Finset.mem_image.mpr
        ⟨(a0, b0), Finset.mem_offDiag.mpr ⟨ha0, hb0, hne0⟩, rfl⟩⟩
    have hDpos : ∀ d ∈ D, 0 < d := by
      intro d hd
      rcases Finset.mem_image.mp hd with ⟨p, hp, rfl⟩
      have hne := (Finset.mem_offDiag.mp hp).2.2
      exact dist_pos.mpr hne
    let δ := D.min' hDne
    have hδpos : 0 < δ := hDpos δ (Finset.min'_mem D hDne)
    refine ⟨δ / 8, by linarith, ?_⟩
    intro t ht t' ht' hne
    have hmem : dist t t' ∈ D :=
      Finset.mem_image.mpr ⟨(t, t'), Finset.mem_offDiag.mpr ⟨ht, ht', hne⟩, rfl⟩
    have hle : δ ≤ dist t t' := Finset.min'_le D (dist t t') hmem
    linarith

noncomputable def tipRadius (T : Finset Plane) : ℝ := (exists_tipRadius T).choose

lemma tipRadius_pos (T : Finset Plane) : 0 < tipRadius T :=
  (exists_tipRadius T).choose_spec.1

lemma tipRadius_sep (T : Finset Plane) {t t' : Plane} (ht : t ∈ T) (ht' : t' ∈ T)
    (hne : t ≠ t') : 4 * tipRadius T < dist t t' :=
  (exists_tipRadius T).choose_spec.2 t ht t' ht' hne

/-! #### Singleton tips and the second planar call -/

abbrev SingIndex {ι : Type} (a : ι → Space) (b : ι → ℝ) :=
  {i : ι // IsSingleton a b i ∧ tip (a i) ≠ north}

noncomputable def tipPoints {ι : Type} [Fintype ι] (a : ι → Space) (b : ι → ℝ) : Finset Plane := by
  classical
  exact Finset.univ.image (fun i : SingIndex a b => project (tip (a i.1)))

noncomputable def tipWeight {ι : Type} [Fintype ι] (a : ι → Space) (b w : ι → ℝ)
    (t : Plane) : ℝ := by
  classical
  exact ∑ i : SingIndex a b, if project (tip (a i.1)) = t then w i.1 else 0

lemma tipWeight_nonneg {ι : Type} [Fintype ι] (a : ι → Space) (b w : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (t : Plane) : 0 ≤ tipWeight a b w t := by
  classical
  unfold tipWeight
  apply Finset.sum_nonneg
  intro i _
  split_ifs
  · exact hw i.1
  · exact le_rfl

noncomputable def totalWeight {ι : Type} [Fintype ι] (w : ι → ℝ) : ℝ := ∑ i, w i

lemma totalWeight_nonneg {ι : Type} [Fintype ι] (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) :
    0 ≤ totalWeight w := by
  exact Finset.sum_nonneg (fun i _ => hw i)

abbrev RegIndex {ι : Type} (a : ι → Space) (b : ι → ℝ) :=
  {i : ι // IsRegular a b i}

abbrev TipIndex {ι : Type} [Fintype ι] (a : ι → Space) (b : ι → ℝ) :=
  {t : Plane // t ∈ tipPoints a b}

abbrev SecondIndex {ι : Type} [Fintype ι] (a : ι → Space) (b : ι → ℝ) :=
  RegIndex a b ⊕ (TipIndex a b × Bool)

noncomputable def secondCenter {ι : Type} [Fintype ι] (a : ι → Space) (b : ι → ℝ)
    (r : ℝ) : SecondIndex a b → Plane
  | Sum.inl i => regCenter a b i.1
  | Sum.inr p => moveX p.1.1 (if p.2 then r else -r)

noncomputable def secondQ {ι : Type} [Fintype ι] (a : ι → Space) (b : ι → ℝ)
    (r : ℝ) : SecondIndex a b → ℝ
  | Sum.inl i => regRadiusSq a b i.1
  | Sum.inr _ => r ^ 2

noncomputable def secondInside {ι : Type} [Fintype ι] (a : ι → Space) (b w : ι → ℝ)
    (_r : ℝ) : SecondIndex a b → ℝ
  | Sum.inl i => regInside a b w i.1
  | Sum.inr p => totalWeight w + 1 + tipWeight a b w p.1.1 / 2

noncomputable def secondOutside {ι : Type} [Fintype ι] (a : ι → Space) (b w : ι → ℝ)
    (_r : ℝ) : SecondIndex a b → ℝ
  | Sum.inl i => regOutside a b w i.1
  | Sum.inr _ => 0

lemma secondQ_pos {ι : Type} [Fintype ι] (a : ι → Space) (b : ι → ℝ)
    (hoff : ∀ i, IsRegular a b i → (a i) 2 ≠ b i) {r : ℝ} (hr : 0 < r) :
    ∀ i : SecondIndex a b, 0 < secondQ a b r i := by
  intro i
  rcases i with i | p
  · exact radiusSq_pos (a i.1) (b i.1) i.2 (hoff i.1 i.2)
  · exact pow_pos hr 2

lemma secondInside_nonneg {ι : Type} [Fintype ι] (a : ι → Space) (b w : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (r : ℝ) :
    ∀ i : SecondIndex a b, 0 ≤ secondInside a b w r i := by
  intro i
  rcases i with i | p
  · by_cases hlt : (a i.1) 2 < b i.1
    · simp [secondInside, regInside, hlt, hw i.1]
    · simp [secondInside, regInside, hlt]
  · simp only [secondInside]
    have hW : 0 ≤ totalWeight w := totalWeight_nonneg w hw
    have hg : 0 ≤ tipWeight a b w p.1.1 := tipWeight_nonneg a b w hw p.1.1
    linarith [div_nonneg hg (by norm_num : (0 : ℝ) ≤ 2)]

lemma secondOutside_nonneg {ι : Type} [Fintype ι] (a : ι → Space) (b w : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (r : ℝ) :
    ∀ i : SecondIndex a b, 0 ≤ secondOutside a b w r i := by
  intro i
  rcases i with i | p
  · by_cases hlt : (a i.1) 2 < b i.1
    · simp [secondOutside, regOutside, hlt]
    · simp [secondOutside, regOutside, hlt, hw i.1]
  · simp [secondOutside]

lemma sum_subtype_ite {α : Type*} [Fintype α] (p : α → Prop) [DecidablePred p]
    (f : α → ℝ) :
    (∑ i : {i : α // p i}, f i.1) = ∑ i, if p i then f i else 0 := by
  rw [← Finset.sum_filter]
  exact (Finset.sum_subtype (Finset.univ.filter p) (fun x => by simp) f).symm

noncomputable def regularTotal {ι : Type} [Fintype ι] (a : ι → Space) (b w : ι → ℝ) : ℝ := by
  classical
  exact ∑ i, if IsRegular a b i then w i else 0

noncomputable def singletonTotal {ι : Type} [Fintype ι] (a : ι → Space) (b w : ι → ℝ) : ℝ := by
  classical
  exact ∑ i, if IsSingleton a b i then w i else 0

lemma regularSideWeight_le_regularTotal {ι : Type} [Fintype ι] (a : ι → Space) (b w : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (x : Plane) :
    regularSideWeight a b w x ≤ regularTotal a b w := by
  classical
  unfold regularSideWeight regularTotal
  apply Finset.sum_le_sum
  intro i _
  by_cases hr : IsRegular a b i
  · by_cases hs : side (a i) (b i) x
    · simp [hr, hs]
    · simp [hr, hs, hw i]
  · simp [hr]

lemma tipWeight_le_singletonTotal {ι : Type} [Fintype ι] (a : ι → Space) (b w : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (t : Plane) :
    tipWeight a b w t ≤ singletonTotal a b w := by
  classical
  unfold tipWeight singletonTotal
  rw [sum_subtype_ite (fun i : ι => IsSingleton a b i ∧ tip (a i) ≠ north)
    (fun i => if project (tip (a i)) = t then w i else 0)]
  apply Finset.sum_le_sum
  intro i _
  by_cases hs : IsSingleton a b i
  · by_cases hnt : tip (a i) ≠ north
    · by_cases hp : project (tip (a i)) = t
      · simp only [ite_eq_left (show IsSingleton a b i ∧ tip (a i) ≠ north from ⟨hs, hnt⟩),
          ite_eq_left hs, ite_eq_left hp]
        exact le_rfl
      · simp only [ite_eq_left (show IsSingleton a b i ∧ tip (a i) ≠ north from ⟨hs, hnt⟩),
          ite_eq_left hs, ite_eq_right hp]
        exact hw i
    · simp only [ite_eq_right (show ¬ (IsSingleton a b i ∧ tip (a i) ≠ north) from
        fun h => hnt h.2), ite_eq_left hs]
      exact hw i
  · simp only [ite_eq_right (show ¬ (IsSingleton a b i ∧ tip (a i) ≠ north) from
      fun h => hs h.1), ite_eq_right hs]
    exact le_rfl

lemma regularTotal_add_singletonTotal_le_totalWeight {ι : Type} [Fintype ι]
    (a : ι → Space) (b w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) :
    regularTotal a b w + singletonTotal a b w ≤ totalWeight w := by
  classical
  unfold regularTotal singletonTotal totalWeight
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  by_cases hr : IsRegular a b i
  · have hs : ¬ IsSingleton a b i := not_singleton_of_regular a b hr
    simp only [ite_eq_left hr, ite_eq_right hs, add_zero]
    exact le_rfl
  · by_cases hs : IsSingleton a b i
    · simp only [ite_eq_right hr, ite_eq_left hs, zero_add]
      exact le_rfl
    · simp only [ite_eq_right hr, ite_eq_right hs, add_zero]
      exact hw i

lemma regularSideWeight_add_tipWeight_le_totalWeight {ι : Type} [Fintype ι]
    (a : ι → Space) (b w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (x : Plane) (t : Plane) :
    regularSideWeight a b w x + tipWeight a b w t ≤ totalWeight w := by
  have h1 := regularSideWeight_le_regularTotal a b w hw x
  have h2 := tipWeight_le_singletonTotal a b w hw t
  have h3 := regularTotal_add_singletonTotal_le_totalWeight a b w hw
  linarith

noncomputable def tipGadgetScore {ι : Type} [Fintype ι] (a : ι → Space) (b w : ι → ℝ)
    (r : ℝ) (x : Plane) : ℝ := by
  classical
  exact ∑ t : TipIndex a b,
    ((if ‖x - moveX t.1 r‖ ^ 2 ≤ r ^ 2 then
        (totalWeight w + 1 + tipWeight a b w t.1 / 2) else 0) +
      (if ‖x - moveX t.1 (-r)‖ ^ 2 ≤ r ^ 2 then
        (totalWeight w + 1 + tipWeight a b w t.1 / 2) else 0))

lemma circleScore_second_eq {ι : Type} [Fintype ι] (a : ι → Space) (b w : ι → ℝ)
    (r : ℝ) (x : Plane) :
    circleScore (secondCenter a b r) (secondQ a b r)
        (secondInside a b w r) (secondOutside a b w r) x =
      regularSideWeight a b w x + tipGadgetScore a b w r x := by
  classical
  unfold circleScore tipGadgetScore
  rw [Fintype.sum_sum_type]
  congr 1
  · have h : (∑ i : RegIndex a b,
        ((if ‖x - secondCenter a b r (Sum.inl i)‖ ^ 2 ≤ secondQ a b r (Sum.inl i) then
            secondInside a b w r (Sum.inl i) else 0) +
          (if secondQ a b r (Sum.inl i) ≤ ‖x - secondCenter a b r (Sum.inl i)‖ ^ 2 then
            secondOutside a b w r (Sum.inl i) else 0))) =
        circleScore (fun i : {i : ι // IsRegular a b i} => regCenter a b i.1)
          (fun i : {i : ι // IsRegular a b i} => regRadiusSq a b i.1)
          (fun i : {i : ι // IsRegular a b i} => regInside a b w i.1)
          (fun i : {i : ι // IsRegular a b i} => regOutside a b w i.1) x := rfl
    rw [h, circleScore_reg_eq_side]
  · rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro t _
    rw [Fintype.sum_bool]
    simp [secondCenter, secondQ, secondInside, secondOutside]

lemma not_mem_moveX_of_sep {t t' : Plane} {r : ℝ} (hr : 0 < r)
    (hsep : 4 * r < dist t t') :
    ¬ ‖t' - moveX t r‖ ^ 2 ≤ r ^ 2 ∧ ¬ ‖t' - moveX t (-r)‖ ^ 2 ≤ r ^ 2 := by
  rw [dist_comm] at hsep
  constructor
  · intro h
    have hle := dist_le_two_mul_of_mem_moveX t t' (d := r) rfl hr.le h
    linarith
  · intro h
    have hle := dist_le_two_mul_of_mem_moveX t t' (d := -r) (by ring) hr.le h
    linarith

lemma eq_of_mem_moveX_of_sep {t t' x : Plane} {d d' r : ℝ} (hr : 0 < r)
    (hsep : 4 * r < dist t t') (hd : d ^ 2 = r ^ 2) (hd' : d' ^ 2 = r ^ 2)
    (hx : ‖x - moveX t d‖ ^ 2 ≤ r ^ 2) (hx' : ‖x - moveX t' d'‖ ^ 2 ≤ r ^ 2) :
    t = t' := by
  by_contra hne
  have h1 := dist_le_two_mul_of_mem_moveX t x hd hr.le hx
  have h2 := dist_le_two_mul_of_mem_moveX t' x hd' hr.le hx'
  have htri : dist t t' ≤ dist t x + dist x t' := dist_triangle t x t'
  rw [dist_comm t x] at htri
  linarith

lemma tipGadgetScore_at_tip {ι : Type} [Fintype ι] (a : ι → Space) (b w : ι → ℝ)
    {r : ℝ} (hr : 0 < r)
    (hsep : ∀ t ∈ tipPoints a b, ∀ t' ∈ tipPoints a b, t ≠ t' → 4 * r < dist t t')
    (t0 : TipIndex a b) :
    tipGadgetScore a b w r t0.1 =
      2 * (totalWeight w + 1) + tipWeight a b w t0.1 := by
  classical
  unfold tipGadgetScore
  rw [Finset.sum_eq_single t0]
  · have hmem1 : ‖t0.1 - moveX t0.1 r‖ ^ 2 ≤ r ^ 2 := by
      rw [norm_sq_sub_moveX_self]
    have hmem2 : ‖t0.1 - moveX t0.1 (-r)‖ ^ 2 ≤ r ^ 2 := by
      rw [norm_sq_sub_moveX_self]
      ring_nf
      exact le_rfl
    rw [ite_eq_left hmem1, ite_eq_left hmem2]
    ring
  · intro t _ hne
    have htne : t.1 ≠ t0.1 := fun h => hne (Subtype.ext h)
    have hnot := not_mem_moveX_of_sep hr (hsep t.1 t.2 t0.1 t0.2 htne)
    rw [ite_eq_right hnot.1, ite_eq_right hnot.2, add_zero]
  · intro h
    simp at h

lemma tipGadgetScore_eq_zero_of_no_disk {ι : Type} [Fintype ι]
    (a : ι → Space) (b w : ι → ℝ) {r : ℝ} {x : Plane}
    (hno : ∀ t : TipIndex a b,
      ¬ ‖x - moveX t.1 r‖ ^ 2 ≤ r ^ 2 ∧ ¬ ‖x - moveX t.1 (-r)‖ ^ 2 ≤ r ^ 2) :
    tipGadgetScore a b w r x = 0 := by
  classical
  unfold tipGadgetScore
  apply Finset.sum_eq_zero
  intro t _
  rw [ite_eq_right (hno t).1, ite_eq_right (hno t).2, zero_add]

lemma tipGadgetScore_eq_one_of_disk {ι : Type} [Fintype ι]
    (a : ι → Space) (b w : ι → ℝ) {r : ℝ} (hr : 0 < r)
    (hsep : ∀ t ∈ tipPoints a b, ∀ t' ∈ tipPoints a b, t ≠ t' → 4 * r < dist t t')
    {x : Plane} (hxT : x ∉ tipPoints a b) (t0 : TipIndex a b)
    (hsign : ‖x - moveX t0.1 r‖ ^ 2 ≤ r ^ 2 ∨ ‖x - moveX t0.1 (-r)‖ ^ 2 ≤ r ^ 2) :
    tipGadgetScore a b w r x =
      totalWeight w + 1 + tipWeight a b w t0.1 / 2 := by
  classical
  unfold tipGadgetScore
  rw [Finset.sum_eq_single t0]
  · rcases hsign with hp | hm
    · have hm' : ¬ ‖x - moveX t0.1 (-r)‖ ^ 2 ≤ r ^ 2 := by
        intro hm
        have heq := eq_of_mem_both_moveX t0.1 x hp hm
        exact hxT (heq ▸ t0.2)
      rw [ite_eq_left hp, ite_eq_right hm', add_zero]
    · have hp' : ¬ ‖x - moveX t0.1 r‖ ^ 2 ≤ r ^ 2 := by
        intro hp
        have heq := eq_of_mem_both_moveX t0.1 x hp hm
        exact hxT (heq ▸ t0.2)
      rw [ite_eq_right hp', ite_eq_left hm, zero_add]
  · intro t _ hne
    have htne : t.1 ≠ t0.1 := fun h => hne (Subtype.ext h)
    have hsep' := hsep t.1 t.2 t0.1 t0.2 htne
    have hnot1 : ¬ ‖x - moveX t.1 r‖ ^ 2 ≤ r ^ 2 := by
      intro hmem
      have hmem0 : ‖x - moveX t0.1 r‖ ^ 2 ≤ r ^ 2 ∨
          ‖x - moveX t0.1 (-r)‖ ^ 2 ≤ r ^ 2 := hsign
      rcases hmem0 with h0 | h0
      · exact htne (eq_of_mem_moveX_of_sep hr hsep' rfl rfl hmem h0)
      · exact htne (eq_of_mem_moveX_of_sep hr hsep' rfl (by ring) hmem h0)
    have hnot2 : ¬ ‖x - moveX t.1 (-r)‖ ^ 2 ≤ r ^ 2 := by
      intro hmem
      have hmem0 : ‖x - moveX t0.1 r‖ ^ 2 ≤ r ^ 2 ∨
          ‖x - moveX t0.1 (-r)‖ ^ 2 ≤ r ^ 2 := hsign
      rcases hmem0 with h0 | h0
      · exact htne (eq_of_mem_moveX_of_sep hr hsep' (by ring) rfl hmem h0)
      · exact htne (eq_of_mem_moveX_of_sep hr hsep' (by ring) (by ring) hmem h0)
    rw [ite_eq_right hnot1, ite_eq_right hnot2, add_zero]
  · intro h
    simp at h

lemma regularSideWeight_nonneg {ι : Type} [Fintype ι] (a : ι → Space) (b w : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (x : Plane) : 0 ≤ regularSideWeight a b w x := by
  classical
  unfold regularSideWeight
  apply Finset.sum_nonneg
  intro i _
  split_ifs
  · exact hw i
  · exact le_rfl

lemma singletonTotal_nonneg {ι : Type} [Fintype ι] (a : ι → Space) (b w : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) : 0 ≤ singletonTotal a b w := by
  classical
  unfold singletonTotal
  apply Finset.sum_nonneg
  intro i _
  split_ifs
  · exact hw i
  · exact le_rfl

noncomputable def tipCallRadius {ι : Type} [Fintype ι] (a : ι → Space) (b : ι → ℝ) : ℝ :=
  tipRadius (tipPoints a b)

lemma tipCallRadius_pos {ι : Type} [Fintype ι] (a : ι → Space) (b : ι → ℝ) :
    0 < tipCallRadius a b := tipRadius_pos _

lemma tipCallRadius_sep {ι : Type} [Fintype ι] (a : ι → Space) (b : ι → ℝ)
    {t t' : Plane} (ht : t ∈ tipPoints a b) (ht' : t' ∈ tipPoints a b) (hne : t ≠ t') :
    4 * tipCallRadius a b < dist t t' := tipRadius_sep _ ht ht' hne

noncomputable def secondPlanar
    (solve : {ι : Type} → [Fintype ι] → (ι → Plane) → (ι → ℝ) → (ι → ℝ) → (ι → ℝ) → Plane)
    {ι : Type} [Fintype ι] (a : ι → Space) (b w : ι → ℝ) : Plane :=
  let r := tipCallRadius a b
  solve (secondCenter a b r) (secondQ a b r) (secondInside a b w r) (secondOutside a b w r)

lemma secondPlanar_max
    {solve : {ι : Type} → [Fintype ι] → (ι → Plane) → (ι → ℝ) → (ι → ℝ) → (ι → ℝ) → Plane}
    (hsolve : ExactOnWeightedCircles solve) {ι : Type} [Fintype ι]
    (a : ι → Space) (b w : ι → ℝ)
    (hoff : ∀ i, IsRegular a b i → (a i) 2 ≠ b i) (hw : ∀ i, 0 ≤ w i) (x : Plane) :
    circleScore (secondCenter a b (tipCallRadius a b)) (secondQ a b (tipCallRadius a b))
        (secondInside a b w (tipCallRadius a b)) (secondOutside a b w (tipCallRadius a b)) x ≤
      circleScore (secondCenter a b (tipCallRadius a b)) (secondQ a b (tipCallRadius a b))
        (secondInside a b w (tipCallRadius a b)) (secondOutside a b w (tipCallRadius a b))
        (secondPlanar solve a b w) := by
  unfold secondPlanar
  apply hsolve
  · exact secondQ_pos a b hoff (tipCallRadius_pos a b)
  · exact fun i => ⟨secondInside_nonneg a b w hw _ i, secondOutside_nonneg a b w hw _ i⟩

lemma circleScore_second_not_tip_lt
    {ι : Type} [Fintype ι] (a : ι → Space) (b w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    {r : ℝ} (hr : 0 < r)
    (hsep : ∀ t ∈ tipPoints a b, ∀ t' ∈ tipPoints a b, t ≠ t' → 4 * r < dist t t')
    {x : Plane} (hxT : x ∉ tipPoints a b) :
    circleScore (secondCenter a b r) (secondQ a b r)
        (secondInside a b w r) (secondOutside a b w r) x <
      2 * (totalWeight w + 1) := by
  classical
  rw [circleScore_second_eq]
  by_cases hex : ∃ t : TipIndex a b,
      ‖x - moveX t.1 r‖ ^ 2 ≤ r ^ 2 ∨ ‖x - moveX t.1 (-r)‖ ^ 2 ≤ r ^ 2
  · obtain ⟨t0, hsign⟩ := hex
    rw [tipGadgetScore_eq_one_of_disk a b w hr hsep hxT t0 hsign]
    have hsum := regularSideWeight_add_tipWeight_le_totalWeight a b w hw x t0.1
    have hg : 0 ≤ tipWeight a b w t0.1 := tipWeight_nonneg a b w hw t0.1
    have hW : 0 ≤ totalWeight w := totalWeight_nonneg w hw
    linarith
  · have hno : ∀ t : TipIndex a b,
        ¬ ‖x - moveX t.1 r‖ ^ 2 ≤ r ^ 2 ∧ ¬ ‖x - moveX t.1 (-r)‖ ^ 2 ≤ r ^ 2 := by
      intro t
      constructor
      · intro h
        exact hex ⟨t, Or.inl h⟩
      · intro h
        exact hex ⟨t, Or.inr h⟩
    rw [tipGadgetScore_eq_zero_of_no_disk a b w hno, add_zero]
    have hR := regularSideWeight_le_regularTotal a b w hw x
    have hT := regularTotal_add_singletonTotal_le_totalWeight a b w hw
    have hS := singletonTotal_nonneg a b w hw
    have hW : 0 ≤ totalWeight w := totalWeight_nonneg w hw
    linarith

lemma circleScore_second_at_tip_ge
    {ι : Type} [Fintype ι] (a : ι → Space) (b w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    {r : ℝ} (hr : 0 < r)
    (hsep : ∀ t ∈ tipPoints a b, ∀ t' ∈ tipPoints a b, t ≠ t' → 4 * r < dist t t')
    (t0 : TipIndex a b) :
    2 * (totalWeight w + 1) ≤
      circleScore (secondCenter a b r) (secondQ a b r)
        (secondInside a b w r) (secondOutside a b w r) t0.1 := by
  rw [circleScore_second_eq, tipGadgetScore_at_tip a b w hr hsep t0]
  have hR := regularSideWeight_nonneg a b w hw t0.1
  have hg := tipWeight_nonneg a b w hw t0.1
  linarith

lemma secondPlanar_mem_tipPoints
    {solve : {ι : Type} → [Fintype ι] → (ι → Plane) → (ι → ℝ) → (ι → ℝ) → (ι → ℝ) → Plane}
    (hsolve : ExactOnWeightedCircles solve) {ι : Type} [Fintype ι]
    (a : ι → Space) (b w : ι → ℝ)
    (hoff : ∀ i, IsRegular a b i → (a i) 2 ≠ b i) (hw : ∀ i, 0 ≤ w i)
    (hne : (tipPoints a b).Nonempty) :
    secondPlanar solve a b w ∈ tipPoints a b := by
  classical
  let r := tipCallRadius a b
  have hr : 0 < r := tipCallRadius_pos a b
  have hsep : ∀ t ∈ tipPoints a b, ∀ t' ∈ tipPoints a b, t ≠ t' → 4 * r < dist t t' :=
    fun t ht t' ht' h => tipCallRadius_sep a b ht ht' h
  by_contra hxT
  obtain ⟨t0, ht0⟩ := hne
  let t0i : TipIndex a b := ⟨t0, ht0⟩
  have hmax := secondPlanar_max hsolve a b w hoff hw t0
  have hlt := circleScore_second_not_tip_lt a b w hw hr hsep hxT
  have hge := circleScore_second_at_tip_ge a b w hw hr hsep t0i
  have hmax' : circleScore (secondCenter a b r) (secondQ a b r)
      (secondInside a b w r) (secondOutside a b w r) t0 ≤
    circleScore (secondCenter a b r) (secondQ a b r)
      (secondInside a b w r) (secondOutside a b w r) (secondPlanar solve a b w) := hmax
  linarith

lemma tipWeight_eq_zero_of_not_mem {ι : Type} [Fintype ι] (a : ι → Space) (b w : ι → ℝ)
    {t : Plane} (ht : t ∉ tipPoints a b) : tipWeight a b w t = 0 := by
  classical
  unfold tipWeight
  apply Finset.sum_eq_zero
  intro i _
  have hne : project (tip (a i.1)) ≠ t := by
    intro h
    have hmem : project (tip (a i.1)) ∈ tipPoints a b := by
      unfold tipPoints
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
    exact ht (h ▸ hmem)
  rw [ite_eq_right hne]

lemma singletonLiftWeight_eq_tipWeight {ι : Type} [Fintype ι] (a : ι → Space)
    (b w : ι → ℝ) (t : Plane) :
    singletonLiftWeight a b w t = tipWeight a b w t := by
  classical
  unfold singletonLiftWeight tipWeight
  rw [sum_subtype_ite (fun i : ι => IsSingleton a b i ∧ tip (a i) ≠ north)
    (fun i => if project (tip (a i)) = t then w i else 0)]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hs : IsSingleton a b i
  · have hunit : ‖tip (a i)‖ = 1 := norm_tip hs.1
    by_cases hnt : tip (a i) ≠ north
    · by_cases hp : project (tip (a i)) = t
      · have hlift : lift t = tip (a i) := by
          rw [← hp, lift_project hunit hnt]
        rw [ite_eq_left (show IsSingleton a b i ∧ lift t = tip (a i) from ⟨hs, hlift⟩),
          ite_eq_left (show IsSingleton a b i ∧ tip (a i) ≠ north from ⟨hs, hnt⟩),
          ite_eq_left hp]
      · have hnotlift : ¬ lift t = tip (a i) := by
          intro h
          apply hp
          rw [← h, project_lift t]
        rw [ite_eq_right (show ¬ (IsSingleton a b i ∧ lift t = tip (a i)) from
            fun h => hnotlift h.2),
          ite_eq_left (show IsSingleton a b i ∧ tip (a i) ≠ north from ⟨hs, hnt⟩),
          ite_eq_right hp]
    · have hnotlift : ¬ lift t = tip (a i) := by
        intro h
        apply hnt
        rw [← h]
        exact lift_ne_north t
      rw [ite_eq_right (show ¬ (IsSingleton a b i ∧ lift t = tip (a i)) from
          fun h => hnotlift h.2),
        ite_eq_right (show ¬ (IsSingleton a b i ∧ tip (a i) ≠ north) from fun h => hnt h.2)]
  · rw [ite_eq_right (show ¬ (IsSingleton a b i ∧ lift t = tip (a i)) from fun h => hs h.1),
      ite_eq_right (show ¬ (IsSingleton a b i ∧ tip (a i) ≠ north) from fun h => hs h.1)]

lemma capWeight_lift_eq {ι : Type} [Fintype ι] (a : ι → Space) (b w : ι → ℝ)
    (hoff : ∀ i, IsRegular a b i → (a i) 2 ≠ b i) (x : Plane) :
    capWeight a b w (lift x) =
      fullWeight a b w + regularSideWeight a b w x + singletonLiftWeight a b w x := by
  classical
  rw [capWeight_decomp a b w (norm_lift x), regularCovered_lift_eq a b w hoff x]
  unfold fullWeight singletonLiftWeight
  rfl

lemma secondPlanar_tip_max
    {solve : {ι : Type} → [Fintype ι] → (ι → Plane) → (ι → ℝ) → (ι → ℝ) → (ι → ℝ) → Plane}
    (hsolve : ExactOnWeightedCircles solve) {ι : Type} [Fintype ι]
    (a : ι → Space) (b w : ι → ℝ)
    (hoff : ∀ i, IsRegular a b i → (a i) 2 ≠ b i) (hw : ∀ i, 0 ≤ w i)
    (hne : (tipPoints a b).Nonempty) (t : TipIndex a b) :
    regularSideWeight a b w t.1 + tipWeight a b w t.1 ≤
      regularSideWeight a b w (secondPlanar solve a b w) +
        tipWeight a b w (secondPlanar solve a b w) := by
  classical
  let r := tipCallRadius a b
  have hr : 0 < r := tipCallRadius_pos a b
  have hsep : ∀ t ∈ tipPoints a b, ∀ t' ∈ tipPoints a b, t ≠ t' → 4 * r < dist t t' :=
    fun t ht t' ht' h => tipCallRadius_sep a b ht ht' h
  have hx2 : secondPlanar solve a b w ∈ tipPoints a b :=
    secondPlanar_mem_tipPoints hsolve a b w hoff hw hne
  let t2 : TipIndex a b := ⟨secondPlanar solve a b w, hx2⟩
  have hmax := secondPlanar_max hsolve a b w hoff hw t.1
  have hscore_t := circleScore_second_eq a b w r t.1
  have hscore_x := circleScore_second_eq a b w r (secondPlanar solve a b w)
  change circleScore (secondCenter a b r) (secondQ a b r)
      (secondInside a b w r) (secondOutside a b w r) t.1 ≤
    circleScore (secondCenter a b r) (secondQ a b r)
      (secondInside a b w r) (secondOutside a b w r) (secondPlanar solve a b w) at hmax
  rw [hscore_t, hscore_x] at hmax
  rw [tipGadgetScore_at_tip a b w hr hsep t,
    tipGadgetScore_at_tip a b w hr hsep t2] at hmax
  dsimp only [t2] at hmax
  linarith

noncomputable def admissibleCandidateSet
    (solve : {ι : Type} → [Fintype ι] → (ι → Plane) → (ι → ℝ) → (ι → ℝ) → (ι → ℝ) → Plane)
    {ι : Type} [Fintype ι] (a : ι → Space) (b w : ι → ℝ) : Finset Space :=
  {north, lift (firstPlanar solve a b w), lift (secondPlanar solve a b w)}

lemma admissibleCandidateSet_nonempty
    (solve : {ι : Type} → [Fintype ι] → (ι → Plane) → (ι → ℝ) → (ι → ℝ) → (ι → ℝ) → Plane)
    {ι : Type} [Fintype ι] (a : ι → Space) (b w : ι → ℝ) :
    (admissibleCandidateSet solve a b w).Nonempty := by
  exact ⟨north, by simp [admissibleCandidateSet]⟩

noncomputable def solveAdmissible
    (solve : {ι : Type} → [Fintype ι] → (ι → Plane) → (ι → ℝ) → (ι → ℝ) → (ι → ℝ) → Plane)
    {ι : Type} [Fintype ι] (a : ι → Space) (b w : ι → ℝ) : Space :=
  (Finset.exists_max_image (admissibleCandidateSet solve a b w)
    (fun v => capWeight a b w v) (admissibleCandidateSet_nonempty solve a b w)).choose

lemma solveAdmissible_mem
    (solve : {ι : Type} → [Fintype ι] → (ι → Plane) → (ι → ℝ) → (ι → ℝ) → (ι → ℝ) → Plane)
    {ι : Type} [Fintype ι] (a : ι → Space) (b w : ι → ℝ) :
    solveAdmissible solve a b w ∈ admissibleCandidateSet solve a b w :=
  (Finset.exists_max_image (admissibleCandidateSet solve a b w)
    (fun v => capWeight a b w v) (admissibleCandidateSet_nonempty solve a b w)).choose_spec.1

lemma solveAdmissible_max
    (solve : {ι : Type} → [Fintype ι] → (ι → Plane) → (ι → ℝ) → (ι → ℝ) → (ι → ℝ) → Plane)
    {ι : Type} [Fintype ι] (a : ι → Space) (b w : ι → ℝ)
    {v : Space} (hv : v ∈ admissibleCandidateSet solve a b w) :
    capWeight a b w v ≤ capWeight a b w (solveAdmissible solve a b w) :=
  (Finset.exists_max_image (admissibleCandidateSet solve a b w)
    (fun v => capWeight a b w v) (admissibleCandidateSet_nonempty solve a b w)).choose_spec.2 v hv

lemma solveAdmissible_unit
    (solve : {ι : Type} → [Fintype ι] → (ι → Plane) → (ι → ℝ) → (ι → ℝ) → (ι → ℝ) → Plane)
    {ι : Type} [Fintype ι] (a : ι → Space) (b w : ι → ℝ) :
    ‖solveAdmissible solve a b w‖ = 1 := by
  have hm := solveAdmissible_mem solve a b w
  simp only [admissibleCandidateSet, Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with h | h | h
  · rw [h]; exact norm_north
  · rw [h]; exact norm_lift _
  · rw [h]; exact norm_lift _

theorem solveAdmissible_spec
    {solve : {ι : Type} → [Fintype ι] → (ι → Plane) → (ι → ℝ) → (ι → ℝ) → (ι → ℝ) → Plane}
    (hsolve : ExactOnWeightedCircles solve) {ι : Type} [Fintype ι]
    (a : ι → Space) (b w : ι → ℝ)
    (hoff : ∀ i, IsRegular a b i → (a i) 2 ≠ b i) (hw : ∀ i, 0 ≤ w i) :
    ‖solveAdmissible solve a b w‖ = 1 ∧
      ∀ v : Space, ‖v‖ = 1 →
        capWeight a b w v ≤ capWeight a b w (solveAdmissible solve a b w) := by
  classical
  refine ⟨solveAdmissible_unit solve a b w, ?_⟩
  intro v hv
  by_cases hvn : v = north
  · subst hvn
    exact solveAdmissible_max solve a b w (by simp [admissibleCandidateSet])
  · let x := project v
    have hlift_v : lift x = v := by
      dsimp only [x]
      exact lift_project hv hvn
    rw [← hlift_v]
    have hC1 : lift (firstPlanar solve a b w) ∈ admissibleCandidateSet solve a b w := by
      simp [admissibleCandidateSet]
    have hC2 : lift (secondPlanar solve a b w) ∈ admissibleCandidateSet solve a b w := by
      simp [admissibleCandidateSet]
    by_cases htip : x ∈ tipPoints a b
    · let t : TipIndex a b := ⟨x, htip⟩
      have hne : (tipPoints a b).Nonempty := ⟨x, htip⟩
      have hx2 : secondPlanar solve a b w ∈ tipPoints a b :=
        secondPlanar_mem_tipPoints hsolve a b w hoff hw hne
      have htipmax := secondPlanar_tip_max hsolve a b w hoff hw hne t
      have hscore_v := capWeight_lift_eq a b w hoff x
      have hscore_x2 := capWeight_lift_eq a b w hoff (secondPlanar solve a b w)
      have hg_v := singletonLiftWeight_eq_tipWeight a b w x
      have hg_x2 := singletonLiftWeight_eq_tipWeight a b w (secondPlanar solve a b w)
      have hle_u2 : capWeight a b w (lift x) ≤
          capWeight a b w (lift (secondPlanar solve a b w)) := by
        rw [hscore_v, hscore_x2, hg_v, hg_x2]
        have h := htipmax
        dsimp only [t] at h
        linarith
      exact hle_u2.trans (solveAdmissible_max solve a b w hC2)
    · have hgw : tipWeight a b w x = 0 := tipWeight_eq_zero_of_not_mem a b w htip
      have hsing : singletonLiftWeight a b w x = 0 := by
        rw [singletonLiftWeight_eq_tipWeight, hgw]
      have hRmax := firstPlanar_max hsolve a b w hoff hw x
      have hge1 := capWeight_lift_ge a b w hoff hw (firstPlanar solve a b w)
      have hscore_v := capWeight_lift_eq a b w hoff x
      have hle_u1 : capWeight a b w (lift x) ≤
          capWeight a b w (lift (firstPlanar solve a b w)) := by
        rw [hscore_v, hsing]
        linarith
      exact hle_u1.trans (solveAdmissible_max solve a b w hC1)

noncomputable def capSolve
    (solve : {ι : Type} → [Fintype ι] → (ι → Plane) → (ι → ℝ) → (ι → ℝ) → (ι → ℝ) → Plane)
    {ι : Type} [Fintype ι] (a : ι → Space) (b w : ι → ℝ) : Space :=
  let e := chosenFrame a b
  e.symm (solveAdmissible solve (fun i => e (a i)) b w)

theorem cap_solver_from_planar_solver
    (solve : {ι : Type} → [Fintype ι] → (ι → Plane) → (ι → ℝ) → (ι → ℝ) → (ι → ℝ) → Plane)
    (hsolve : ExactOnWeightedCircles solve) :
    ExactOnWeightedCaps (capSolve solve) := by
  intro ι _ a b w hw
  let e := chosenFrame a b
  let A := fun i : ι => e (a i)
  have hoffA : ∀ i, IsRegular A b i → (A i) 2 ≠ b i := by
    intro i hr
    have hri : |b i| < ‖a i‖ := by
      change |b i| < ‖e (a i)‖ at hr
      rwa [e.norm_map] at hr
    have hoff := chosenFrame_off a b i hri
    simpa only [A, e] using hoff
  have hspec := solveAdmissible_spec hsolve A b w hoffA hw
  constructor
  · change ‖e.symm (solveAdmissible solve A b w)‖ = 1
    rw [e.symm.norm_map]
    exact hspec.1
  · intro u hu
    change capWeight a b w u ≤
      capWeight a b w (e.symm (solveAdmissible solve A b w))
    have hframe_u : capWeight A b w (e u) = capWeight a b w u :=
      capWeight_frame e a b w u
    have hframe_out : capWeight A b w (solveAdmissible solve A b w) =
        capWeight a b w (e.symm (solveAdmissible solve A b w)) := by
      have h := capWeight_frame e a b w (e.symm (solveAdmissible solve A b w))
      have he : e (e.symm (solveAdmissible solve A b w)) =
          solveAdmissible solve A b w := e.apply_symm_apply _
      simpa only [A, he] using h
    rw [← hframe_u, ← hframe_out]
    exact hspec.2 (e u) (by rw [e.norm_map, hu])

lemma card_reg_add_sing_le {ι : Type} [Fintype ι] (a : ι → Space) (b : ι → ℝ) :
    Fintype.card (RegIndex a b) + Fintype.card (SingIndex a b) ≤ Fintype.card ι := by
  classical
  rw [← Fintype.card_sum]
  apply Fintype.card_le_of_injective
    (fun x : RegIndex a b ⊕ SingIndex a b =>
      match x with
      | Sum.inl i => i.1
      | Sum.inr j => j.1)
  intro x y hxy
  rcases x with i | j <;> rcases y with k | l
  · exact congrArg Sum.inl (Subtype.ext hxy)
  · exfalso
    have hi : i.1 = l.1 := hxy
    exact not_singleton_of_regular a b i.2 (hi.symm ▸ l.2.1)
  · exfalso
    have hj : j.1 = k.1 := hxy
    exact not_singleton_of_regular a b k.2 (hj.symm ▸ j.2.1)
  · exact congrArg Sum.inr (Subtype.ext hxy)

lemma card_tipIndex_le_singIndex {ι : Type} [Fintype ι] (a : ι → Space) (b : ι → ℝ) :
    Fintype.card (TipIndex a b) ≤ Fintype.card (SingIndex a b) := by
  classical
  apply Fintype.card_le_of_surjective
    (fun i : SingIndex a b =>
      (⟨project (tip (a i.1)), by
        unfold tipPoints
        exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩ : TipIndex a b))
  rintro ⟨t, ht⟩
  unfold tipPoints at ht
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ht
  exact ⟨i, rfl⟩

lemma card_secondIndex_le_two_mul {ι : Type} [Fintype ι] (a : ι → Space) (b : ι → ℝ) :
    Fintype.card (SecondIndex a b) ≤ 2 * Fintype.card ι := by
  classical
  have htip := card_tipIndex_le_singIndex a b
  have hdisj := card_reg_add_sing_le a b
  change Fintype.card (RegIndex a b ⊕ (TipIndex a b × Bool)) ≤ _
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool]
  nlinarith

lemma card_regIndex_le_two_mul {ι : Type} [Fintype ι] (a : ι → Space) (b : ι → ℝ) :
    Fintype.card (RegIndex a b) ≤ 2 * Fintype.card ι := by
  have h : Fintype.card (RegIndex a b) ≤ Fintype.card ι := by
    simpa only [RegIndex] using (Fintype.card_subtype_le (fun i : ι => IsRegular a b i))
  omega

lemma card_planarCapIndex {ι : Type} [Fintype ι] :
    Fintype.card (ι × Bool) = 2 * Fintype.card ι := by
  rw [Fintype.card_prod, Fintype.card_bool]
  ring

end
end Lumii.CapTransfer
