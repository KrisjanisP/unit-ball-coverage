import Lumii.Localize.Offsets

/-! A sparse instance with two separated clouds and no feasible triples. -/

open Lumii.SphereChart Lumii.Driver.Consensus

namespace Lumii.Localize.Implicit
noncomputable section

private def e1 : Space := EuclideanSpace.single 0 1

def spacedP (n : ℕ) (i : Fin n) : Space :=
  (10 * (n : ℝ) * (i.val : ℝ)) • e1

def spacedQ (n : ℕ) (j : Fin n) : Space :=
  (10 * (j.val : ℝ)) • e1

private theorem spacedP_first {n : ℕ} (i : Fin n) :
    spacedP n i 0 = 10 * (n : ℝ) * (i.val : ℝ) := by
  simp [spacedP, e1, PiLp.smul_apply, smul_eq_mul]

private theorem spacedQ_first {n : ℕ} (j : Fin n) :
    spacedQ n j 0 = 10 * (j.val : ℝ) := by
  simp [spacedQ, e1, PiLp.smul_apply, smul_eq_mul]

private theorem spaced_first_gap {x y : Space} {a b : ℤ}
    (hx : x 0 = 10 * (a : ℝ)) (hy : y 0 = 10 * (b : ℝ)) (h : a ≠ b) :
    10 ≤ |x 0 - y 0| := by
  have hi : (1 : ℤ) ≤ |a - b| := Int.one_le_abs (sub_ne_zero.mpr h)
  have hr : (1 : ℝ) ≤ |(a : ℝ) - (b : ℝ)| := by exact_mod_cast hi
  rw [hx, hy, ← mul_sub, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 10)]
  linarith only [hr]

private theorem first_gap_le_dist (x y : Space) : |x 0 - y 0| ≤ dist x y := by
  simpa only [Real.dist_eq] using PiLp.dist_apply_le x y 0

theorem spacedP_separated (n : ℕ) : Separated (spacedP n) := by
  intro i j h
  have hn : 0 < n := Nat.zero_lt_of_lt i.isLt
  have hij : (n : ℤ) * (i.val : ℤ) ≠ (n : ℤ) * (j.val : ℤ) := by
    intro he
    apply h ∘ Fin.ext ∘ Nat.mul_left_cancel hn
    exact_mod_cast he
  have hp (k : Fin n) : spacedP n k 0 = 10 * (((n : ℤ) * (k.val : ℤ) : ℤ) : ℝ) := by
    push_cast
    rw [spacedP_first, mul_assoc]
  exact (by norm_num : (2 : ℝ) < 10).trans_le
    ((spaced_first_gap (hp i) (hp j) hij).trans (first_gap_le_dist _ _))

theorem spacedQ_separated (n : ℕ) : Separated (spacedQ n) := by
  intro i j h
  have hij : (i.val : ℤ) ≠ (j.val : ℤ) := by
    intro he
    apply h ∘ Fin.ext
    exact_mod_cast he
  have hq (k : Fin n) : spacedQ n k 0 = 10 * ((k.val : ℤ) : ℝ) := by
    simpa only [Int.cast_natCast] using spacedQ_first k
  exact (by norm_num : (2 : ℝ) < 10).trans_le
    ((spaced_first_gap (hq i) (hq j) hij).trans (first_gap_le_dist _ _))

private def spacedCode {n : ℕ} (e : Fin n × Fin n) : ℤ :=
  (e.2.val : ℤ) - (n : ℤ) * (e.1.val : ℤ)

-- For first index i, the codes range from -n*i to -n*i+n-1.
private theorem spacedCode_lt {n : ℕ} {e f : Fin n × Fin n}
    (h : e.1 < f.1) : spacedCode f < spacedCode e := by
  have hm := Nat.mul_le_mul_left n (Nat.succ_le_of_lt (Fin.lt_def.mp h))
  rw [Nat.succ_eq_add_one, Nat.mul_add, Nat.mul_one] at hm
  have hm' : (n : ℤ) * (e.1.val : ℤ) + (n : ℤ) ≤ (n : ℤ) * (f.1.val : ℤ) := by
    exact_mod_cast hm
  have hf : (f.2.val : ℤ) < (n : ℤ) := by exact_mod_cast f.2.isLt
  have he : 0 ≤ (e.2.val : ℤ) := by positivity
  unfold spacedCode
  omega

private theorem spacedCode_injective (n : ℕ) : Function.Injective (@spacedCode n) := by
  intro e f h
  obtain hl | he | hr := lt_trichotomy e.1 f.1
  · exact ((spacedCode_lt hl).ne h.symm).elim
  · refine Prod.ext he (Fin.ext ?_)
    unfold spacedCode at h
    rw [he] at h
    omega
  · exact ((spacedCode_lt hr).ne h).elim

private theorem spaced_shifts_first {n : ℕ} (e : Fin n × Fin n) :
    shifts (spacedP n) (spacedQ n) e 0 = 10 * (spacedCode e : ℝ) := by
  rw [shifts, PiLp.sub_apply, spacedP_first, spacedQ_first]
  unfold spacedCode
  push_cast
  ring

theorem spaced_shifts_first_gap {n : ℕ} {e f : Fin n × Fin n} (h : e ≠ f) :
    10 ≤ |shifts (spacedP n) (spacedQ n) e 0 - shifts (spacedP n) (spacedQ n) f 0| :=
  spaced_first_gap (spaced_shifts_first e) (spaced_shifts_first f)
    ((spacedCode_injective n).ne h)

theorem spaced_shifts_dist {n : ℕ} {e f : Fin n × Fin n} (h : e ≠ f) :
    10 ≤ dist (shifts (spacedP n) (spacedQ n) e) (shifts (spacedP n) (spacedQ n) f) :=
  (spaced_shifts_first_gap h).trans (first_gap_le_dist _ _)

theorem spaced_count (n : ℕ) : count (shifts (spacedP n) (spacedQ n)) = 0 := by
  classical
  rw [count, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro s hs
  obtain ⟨hc, x, hx⟩ := Finset.mem_filter.mp hs
  have hcard := (Finset.mem_powersetCard.mp hc).2
  obtain ⟨e, he, f, hf, hef⟩ := Finset.one_lt_card.mp (by omega : 1 < s.card)
  have ht := dist_triangle_left (shifts (spacedP n) (spacedQ n) e)
    (shifts (spacedP n) (spacedQ n) f) x
  linarith only [spaced_shifts_dist hef, ht, hx e he, hx f hf]

/-- Every conceptual leaf for the unsnapped target contains at most one label. -/
theorem spaced_leaf_card_le_one {n : ℕ} (L : List (Fin n × Fin n))
    {X : List (Fin n × Fin n)} (hx : X ∈ family (keys (spacedP n) (spacedQ n)) L) :
    X.toFinset.card ≤ 1 := by
  have hc : ∀ i j, spacedQ n i j ≤ spacedQ n i j ∧ spacedQ n i j ≤ spacedQ n i j + 1 :=
    fun _ _ => ⟨le_rfl, le_add_of_nonneg_right zero_le_one⟩
  obtain ⟨a, ha⟩ := keys_box (spacedP n) (spacedQ n) (spacedQ n) hc L hx 0
  rw [Finset.card_le_one]
  intro e he f hf
  by_contra h
  have hgap := spaced_shifts_first_gap h
  have habs : |shifts (spacedP n) (spacedQ n) e 0 - shifts (spacedP n) (spacedQ n) f 0| ≤ 7 := by
    rw [abs_le]
    obtain ⟨hel, heu⟩ := ha e he
    obtain ⟨hfl, hfu⟩ := ha f hf
    norm_num at heu hfu
    constructor <;> linarith only [hel, heu, hfl, hfu]
  linarith only [hgap, habs]

theorem spaced_leaf_length_le_one {n : ℕ} (L : List (Fin n × Fin n)) (hn : L.Nodup)
    {X : List (Fin n × Fin n)} (hx : X ∈ family (keys (spacedP n) (spacedQ n)) L) :
    X.length ≤ 1 := by
  rw [← List.toFinset_card_of_nodup (family_nodup _ L hn hx)]
  exact spaced_leaf_card_le_one L hx

end
end Lumii.Localize.Implicit
