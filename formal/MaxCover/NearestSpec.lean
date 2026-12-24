import Lumii.Localize.NearTight
import Lumii.Localize.NearOne
import Lumii.Localize.NearQuotas
import Lumii.Localize.NearPerturb

/-! Statement and endpoint regressions for near-full menus and nearest quotas.
The numerical perturbation tests take endpoint bounds as hypotheses. -/

open Lumii.Driver.Consensus Lumii.SphereChart
open Lumii.Localize Lumii.Localize.Nearest Lumii.ScoreBound
open scoped BigOperators

namespace MaxCover.NearestSpec

noncomputable section
open scoped Classical

section Statements

/-- In the representation guarantee a fixed menu must both bound and attain
the optimum, for every admissible assignment of weights. -/
theorem represents_statement {I X : Type} (R : X → Finset I) (F : Finset ((I → ℝ) → ℝ))
    (W : (I → ℝ) → Prop) :
    Represents R F W ↔ ∀ w : I → ℝ, W w → ∃ x : X,
      (∀ y : X, (∑ i ∈ R y, w i) ≤ ∑ i ∈ R x, w i) ∧
      (∀ f ∈ F, f w ≤ ∑ i ∈ R x, w i) ∧
      ∃ f ∈ F, f w = ∑ i ∈ R x, w i :=
  Iff.rfl

theorem near_full_minimum_statement :
    ∀ D : ℕ, 2 ≤ D →
      ∃ C : ℕ, 0 < C ∧ ∀ N k : ℕ, 0 < N → k ≤ N → ∀ L : ℝ, 1 < L →
        let B : ℕ := 1 + k * (min N ⌊L * (k : ℝ)⌋₊) ^ (D - 1)
        ∃ (I : Type) (_ : Fintype I) (p : I → EuclideanSpace ℝ (Fin D)),
          Fintype.card I = N ∧ Function.Injective p ∧
          (∀ (i : I) (j : Fin D), ∃ t : ℚ, p i j = (t : ℝ)) ∧
          (∃ x : EuclideanSpace ℝ (Fin D), N ≤ (captured p x).card + k) ∧
          (∀ G : Finset ((I → ℝ) → ℝ), (∀ f ∈ G, Preserves f) →
            Represents (captured p) G (fun w => ∀ i, w i = 1 ∨ w i = L) →
            B ≤ C * G.card) ∧
          ∃ F : Finset ((I → ℝ) → ℝ), B ≤ C * F.card ∧
            F.card ≤ D ^ (D - 1) * B ∧
            (∀ f ∈ F, ∃ g : (I → ℝ) →ₗ[ℝ] ℝ, f = ⇑g) ∧
            Represents (captured p) F (fun w => ∀ i, 1 ≤ w i ∧ w i ≤ L) ∧
            Represents (captured p) F (fun w => ∀ i, w i = 1 ∨ w i = L) :=
  near_full_minimum

theorem cube_lower_statement :
    ∀ D : ℕ, 2 ≤ D →
      ∃ C : ℕ, 0 < C ∧ ∀ N k : ℕ, 0 < N → k ≤ N →
        ∃ (I : Type) (_ : Fintype I) (p : I → EuclideanSpace ℝ (Fin D)),
          Fintype.card I = N ∧ Function.Injective p ∧
          (∀ (i : I) (j : Fin D), ∃ t : ℚ, p i j = (t : ℝ)) ∧
          (∃ x : EuclideanSpace ℝ (Fin D), N ≤ (captured p x).card + k) ∧
          ∀ F : Finset ((I → ℝ) → ℝ), (∀ f ∈ F, Preserves f) →
            Represents (captured p) F (fun w => ∀ i, w i = 0 ∨ w i = 1) →
            1 + k * N ^ (D - 1) ≤ C * F.card :=
  cube_lower

theorem one_miss_statement :
    ∀ d m : ℕ, 1 ≤ d → 1 ≤ m →
      ∃ (I : Type) (_ : Fintype I) (p : I → EuclideanSpace ℝ (Fin (d + 1))),
        Fintype.card I = 2 * d * m + 2 ∧ Function.Injective p ∧
        (∀ (i : I) (j : Fin (d + 1)), ∃ t : ℚ, p i j = (t : ℝ)) ∧
        (∃ x : EuclideanSpace ℝ (Fin (d + 1)), Fintype.card I ≤ (captured p x).card + 1) ∧
        (2 ≤ m → ∀ x : EuclideanSpace ℝ (Fin (d + 1)), (captured p x).card < Fintype.card I) ∧
        (∀ F : Finset ((I → ℝ) → ℝ), (∀ f ∈ F, Preserves f) →
          Represents (captured p) F (fun w => ∀ i, w i = 0 ∨ w i = 1) → m ^ d ≤ F.card) ∧
        ∃ F : Finset ((I → ℝ) → ℝ), F.card ≤ 1 + (d + 2).choose 2 ∧
          (∀ f ∈ F, ∃ g : (I → ℝ) →ₗ[ℝ] ℝ, f = ⇑g) ∧
          Represents (captured p) F (fun w => ∀ i, 1 ≤ w i ∧ w i ≤ 2) :=
  one_miss

theorem nearest_quota_mem_statement :
    ∀ {n : ℕ} {p : Fin n → EuclideanSpace ℝ (Fin 3)} {r : ℝ}
      {s x : EuclideanSpace ℝ (Fin 3)} {q : ℕ} (a : Method),
      0 < r → q ≤ (hits p r x).card →
      (∀ t : EuclideanSpace ℝ (Fin 3), q ≤ (hits p r t).card → dist s x ≤ dist s t) →
      (x, (hits p r x).card) ∈ candidates a p r s :=
  @nearest_quota_mem

theorem job_answers_statement :
    ∀ {n : ℕ} {p : Fin n → EuclideanSpace ℝ (Fin 3)} {r : ℝ}
      {s : EuclideanSpace ℝ (Fin 3)} {L : List (EuclideanSpace ℝ (Fin 3) × ℕ)} (a : Method),
      0 < r → (∀ u : EuclideanSpace ℝ (Fin 3) × ℕ, u ∈ L ↔ u ∈ candidates a p r s) →
      ∀ q : ℕ, match (Profile.answers (fun x => dist s x ^ 2) L n)[q]?.getD none with
      | none => ∀ x : EuclideanSpace ℝ (Fin 3), (hits p r x).card < q
      | some u => u ∈ L ∧ u.2 = (hits p r u.1).card ∧ q ≤ u.2 ∧
          ∀ x : EuclideanSpace ℝ (Fin 3), q ≤ (hits p r x).card →
            dist s u.1 ^ 2 ≤ dist s x ^ 2 ∧
            (dist s x ^ 2 = dist s u.1 ^ 2 → (hits p r x).card ≤ u.2) :=
  @job_answers

end Statements

section MenuCases

/-- At `D = N = L = 2` and `k = 0`, a full hit is required and the
common menu has at most two forms. -/
theorem k_zero :
    ∃ (C : ℕ) (I : Type) (_ : Fintype I) (p : I → Point 2),
      0 < C ∧ Fintype.card I = 2 ∧
      (∃ x : Point 2, (captured p x).card = 2) ∧
      (∀ G : Finset (Score I), (∀ f ∈ G, Preserves f) →
        Represents (captured p) G (fun w => ∀ i, w i = 1 ∨ w i = 2) →
        1 ≤ C * G.card) ∧
      ∃ F : Finset (Score I), 1 ≤ C * F.card ∧ F.card ≤ 2 ∧
        Represents (captured p) F (fun w => ∀ i, 1 ≤ w i ∧ w i ≤ 2) ∧
        Represents (captured p) F (fun w => ∀ i, w i = 1 ∨ w i = 2) := by
  obtain ⟨C, hC, h⟩ := near_full_minimum 2 (by decide)
  obtain ⟨I, inst, p, hc, _, _, ⟨x, hx⟩, hl, F, hb, hu, _, hi, hbin⟩ :=
    h 2 0 (by decide) (by decide) 2 (by norm_num)
  have hfull : (captured p x).card = 2 := by
    have hcard := Finset.card_le_univ (captured p x)
    omega
  exact ⟨C, I, inst, p, hC, hc, ⟨x, hfull⟩, by simpa using hl, F, by simpa using hb,
    by simpa using hu, hi, hbin⟩

/-- At the other endpoint, `k = N = 2`, the planar cube lower bound
has factor `1 + 2 * 2 = 5`. -/
theorem k_all :
    ∃ (C : ℕ) (I : Type) (_ : Fintype I) (p : I → Point 2),
      0 < C ∧ Fintype.card I = 2 ∧
      ∀ F : Finset (Score I), (∀ f ∈ F, Preserves f) →
        Represents (captured p) F (fun w => ∀ i, w i = 0 ∨ w i = 1) →
        5 ≤ C * F.card := by
  obtain ⟨C, hC, h⟩ := cube_lower 2 (by decide)
  obtain ⟨I, inst, p, hc, _, _, _, hl⟩ := h 2 2 (by decide) le_rfl
  exact ⟨C, I, inst, p, hC, hc, hl⟩

/-- The first value in the strict one-miss range gives six planar sites. -/
theorem one_miss_planar :
    ∃ (I : Type) (_ : Fintype I) (p : I → Point 2),
      Fintype.card I = 6 ∧
      (∃ x : Point 2, (captured p x).card = 5) ∧
      (∀ x : Point 2, (captured p x).card ≤ 5) ∧
      (∀ G : Finset (Score I), (∀ f ∈ G, Preserves f) →
        Represents (captured p) G (fun w => ∀ i, w i = 0 ∨ w i = 1) → 2 ≤ G.card) ∧
      ∃ F : Finset (Score I), F.card ≤ 4 ∧
        Represents (captured p) F (fun w => ∀ i, 1 ≤ w i ∧ w i ≤ 2) := by
  obtain ⟨I, inst, p, hc, _, _, ⟨x, hx⟩, hmiss, hl, F, hu, _, hi⟩ :=
    one_miss 1 2 (by decide) (by decide)
  change Fintype.card I = 6 at hc
  have hcap (y : Point 2) : (captured p y).card ≤ 5 := by
    have hy := hmiss le_rfl y
    omega
  exact ⟨I, inst, p, hc, ⟨x, by have := hcap x; omega⟩, hcap, hl, F, hu, hi⟩

end MenuCases

section QuotaCases

variable {n : ℕ} {p : Fin n → Space} {r : ℝ} {s : Space} {L : List (Space × ℕ)}

/-- Zero quota always selects the seed, with its exact count. -/
theorem zero_quota (a : Method) (hr : 0 < r)
    (hL : ∀ u, u ∈ L ↔ u ∈ candidates a p r s) :
    (Profile.answers (fun x => dist s x ^ 2) L n)[0]?.getD none =
      some (s, (hits p r s).card) := by
  have h := job_answers a hr hL 0
  cases he : (Profile.answers (fun x => dist s x ^ 2) L n)[0]?.getD none with
  | none =>
    rw [he] at h
    exact (Nat.not_lt_zero _ (h s)).elim
  | some u =>
    rw [he] at h
    obtain ⟨_, hs, _, hbest⟩ := h
    have hcost := (hbest s (Nat.zero_le _)).1
    rw [dist_self, zero_pow (by decide : (2 : ℕ) ≠ 0)] at hcost
    have hz : dist s u.1 = 0 := sq_eq_zero_iff.mp (le_antisymm hcost (sq_nonneg _))
    have hseed : u.1 = s := (dist_eq_zero.mp hz).symm
    exact congrArg some (Prod.ext hseed (by rwa [← hseed]))

/-- An empty feasible domain returns no answer, even for an in-range quota. -/
theorem empty_quota (a : Method) (hr : 0 < r)
    (hL : ∀ u, u ∈ L ↔ u ∈ candidates a p r s) (q : ℕ)
    (hempty : ∀ x : Space, (hits p r x).card < q) :
    (Profile.answers (fun x => dist s x ^ 2) L n)[q]?.getD none = none := by
  have h := job_answers a hr hL q
  cases he : (Profile.answers (fun x => dist s x ^ 2) L n)[q]?.getD none with
  | none => rfl
  | some u =>
    rw [he] at h
    exact ((hempty u.1).not_ge (h.2.2.1.trans_eq h.2.1)).elim

/-- Empty input: only quota zero is attainable. -/
theorem no_votes (a : Method) (p : Fin 0 → Space) (r : ℝ) (s : Space)
    (hr : 0 < r) (L : List (Space × ℕ))
    (hL : ∀ u, u ∈ L ↔ u ∈ candidates a p r s) :
    (Profile.answers (fun x => dist s x ^ 2) L 0)[0]?.getD none = some (s, 0) ∧
    (Profile.answers (fun x => dist s x ^ 2) L 0)[1]?.getD none = none := by
  have hzero (x : Space) : (hits p r x).card = 0 := by
    simpa using Finset.card_le_univ (hits p r x)
  exact ⟨by simpa only [hzero] using zero_quota a hr hL,
    empty_quota a hr hL 1 (by simp [hzero])⟩

end QuotaCases

section Perturbation

variable {n : ℕ} {v w : Fin n → Space} {s : Space}

/-- The 52/53 implications alone survive at radius `0.300` for vote motion
at most `0.001`. In particular, no maximum depth at `0.301` is assumed. -/
theorem separation_300_001
    (hmove : ∀ i, dist (v i) (w i) ≤ 0.001)
    (hnear : ∃ x : Space, 52 ≤ (hits v 0.299 x).card ∧ dist s x ≤ 0.132)
    (hfar : ∀ x : Space, 53 ≤ (hits v 0.301 x).card → 27 ≤ dist s x) :
    (∃ x : Space, (hits w 0.300 x).card = 52 ∧ dist s x ≤ 0.132) ∧
    ∀ x : Space, 53 ≤ (hits w 0.300 x).card →
      27 ≤ dist s x ∧ Disjoint (hits w 0.300 x) (hits w 0.300 s) := by
  have hin (x : Space) : hits v 0.299 x ⊆ hits w 0.300 x := by
    intro i hi
    have hd := (Finset.mem_filter.mp hi).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    linarith only [dist_triangle x (v i) (w i), hd, hmove i]
  have hout (x : Space) : hits w 0.300 x ⊆ hits v 0.301 x := by
    intro i hi
    have hd := (Finset.mem_filter.mp hi).2
    have hm : dist (w i) (v i) ≤ 0.001 := dist_comm (v i) (w i) ▸ hmove i
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    linarith only [dist_triangle x (w i) (v i), hd, hm]
  have far (x : Space) (hx : 53 ≤ (hits w 0.300 x).card) : 27 ≤ dist s x :=
    hfar x (hx.trans (Finset.card_le_card (hout x)))
  obtain ⟨x, hx, hd⟩ := hnear
  refine ⟨⟨x, ?_, hd⟩, fun y hy => ⟨far y hy, ?_⟩⟩
  · have hlo := hx.trans (Finset.card_le_card (hin x))
    have hhi : ¬53 ≤ (hits w 0.300 x).card := fun h => by linarith only [far x h, hd]
    omega
  · refine Finset.disjoint_left.mpr fun i hi hs => ?_
    have hd' : 2 * (0.300 : ℝ) < dist s y := by linarith only [far y hy]
    exact (distant_disjoint w 0.300 s y hd' i (Finset.mem_filter.mp hs).2).not_ge
      (Finset.mem_filter.mp hi).2

/-- The full `stable_jump` conclusion also fixes the optimum at 53, if
attainment and a matching cap hold at the narrower endpoints. The seed does
not move. -/
theorem stable_jump_300_0001
    (hmove : ∀ i, dist (v i) (w i) ≤ 0.0001)
    (hattain : ∃ x : Space, 53 ≤ (hits v 0.2999 x).card)
    (hcap : ∀ x : Space, (hits v 0.3001 x).card ≤ 53)
    (hnear : ∃ x : Space, 52 ≤ (hits v 0.2999 x).card ∧ dist s x ≤ 0.132)
    (hfar : ∀ x : Space, 53 ≤ (hits v 0.3001 x).card → 27 ≤ dist s x) :
    ((∃ x : Space, (hits w 0.300 x).card = 53) ∧ ∀ x : Space, (hits w 0.300 x).card ≤ 53) ∧
    (∃ x : Space, (hits w 0.300 x).card = 52 ∧ dist s x ≤ 0.132) ∧
    ∀ x : Space, 53 ≤ (hits w 0.300 x).card →
      27 ≤ dist s x ∧ Disjoint (hits w 0.300 x) (hits w 0.300 s) := by
  have hlo : (0.300 : ℝ) - 0.0001 = 0.2999 := by norm_num
  have hhi : (0.300 : ℝ) + 0.0001 = 0.3001 := by norm_num
  have h := stable_jump (r := 0.300) (η := 0) (s := s) (t := s) (M := 53) (A := 0.132)
    (B := 27) (by norm_num) le_rfl hmove (by simp)
    (by simpa only [hlo] using hattain) (by simpa only [hhi] using hcap)
    (by simpa only [hlo] using hnear) (by simpa only [hhi] using hfar) (by norm_num)
  simp only [add_zero, sub_zero] at h
  obtain ⟨hmax, ⟨x, hx, hd⟩, hdist⟩ := h
  refine ⟨hmax, ⟨x, ?_, hd⟩, hdist⟩
  have hlt : ¬53 ≤ (hits w 0.300 x).card := fun h => by linarith only [(hdist x h).1, hd]
  omega

end Perturbation


end
end MaxCover.NearestSpec
