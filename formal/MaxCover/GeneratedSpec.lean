import Lumii.Driver.Build.Ordered

/-! Symbolic boundary and tie checks for the three generated ROMs. -/

namespace MaxCover.GeneratedSpec

open Lumii Lumii.Reduction Lumii.Driver Lumii.Driver.Build
open Lumii.Driver.Addressed.Primitive
open scoped Classical

private theorem empty_planar (p : Fin 0 → Vec 2) (r w v : Fin 0 → ℝ) :
    MachineCircles.answer p r w v = (0, 0) := by
  have htape : MachineCircles.tape p r w v = [] := by
    apply List.eq_nil_of_length_eq_zero
    simp [MachineCircles.tape, PlaneCut.Input.rows]
  obtain ⟨t, _, he, _⟩ := PlaneCut.Ram.Fast.empty
  have hd := (MachineCircles.deadline_spec p r w v (fun i => Fin.elim0 i)
    (fun i => Fin.elim0 i) (List.Perm.refl _)).1
  rw [htape] at hd
  exact Option.some.inj ((hd _ (le_max_left _ t)).symm.trans (he _ (le_max_right _ t)))

/-- The empty planar call returns the origin, not merely an arbitrary optimum. -/
theorem empty_unit :
    ∃ C : ℕ, 0 < C ∧ ∀ p : Fin 0 → Vec 2,
      let z := answer 0 p (fun _ => 1) (fun _ => true) (fun _ => 1)
      z = (0, 0) ∧ covered p z.1 = [] ∧
      Flat.Runs (unitROM 0) (start () p) (finish (0 : Vec 2) 0 ([] : List (Fin 0)))
        (23 * C) C := by
  obtain ⟨C, hC, h⟩ := unit_rom 0
  refine ⟨C, hC, fun p => ?_⟩
  intro z
  obtain ⟨hcount, _, hr⟩ := h 0 p
  have hx : z.1 = 0 := by
    simp only [z, answer, place, planeBase, show List.finRange 0 = [] by decide,
      List.filter_nil, Search.run, scan, List.foldl_nil, Chart.result, Chart.read, empty_planar]
    rfl
  have hl : covered p z.1 = [] := by simp [covered]
  rw [hl, List.length_nil, Nat.cast_zero] at hcount hr
  rw [hx, Nat.zero_add 1, one_pow, Nat.mul_one] at hr
  exact ⟨Prod.ext hx hcount, hl, hr⟩

private theorem both_hits {D : ℕ} (p : Fin 2 → Vec D) (r : Fin 2 → ℝ) (s : Fin 2 → Bool)
    (x y : Vec D) (a : ℝ) (hy₀ : ballHit (p 0) (r 0) (s 0) y)
    (hy₁ : ballHit (p 1) (r 1) (s 1) y) (ha : a = balls p r s (fun _ => 1) x)
    (hmax : balls p r s (fun _ => 1) y ≤ a) :
    a = 2 ∧ ballHit (p 0) (r 0) (s 0) x ∧ ballHit (p 1) (r 1) (s 1) x := by
  rw [balls, Fin.sum_univ_two] at ha hmax
  rw [ite_eq_left hy₀, ite_eq_left hy₁, ha] at hmax
  rw [ha]
  split_ifs at hmax <;> norm_num at hmax
  rename_i h₀ h₁
  norm_num [h₀, h₁]

/-- The two closed unit balls meet only at the origin. Both input formats
produce this same midpoint, count and ordered list of labels. -/
theorem tangent_unit :
    ∃ C : ℕ, 0 < C ∧ ∀ v : Vec 2, ‖v‖ = 1 →
      let p := ![-v, v]
      let z := answer 0 p (fun _ => 1) (fun _ => true) (fun _ => 1)
      z = (0, 2) ∧ covered p z.1 = [0, 1] ∧
      Flat.Runs (weightedROM 0) (start () (fun i => (p i, (1 : ℝ))))
        (finish (0 : Vec 2) 2 ([0, 1] : List (Fin 2))) (23 * (C * 3^2)) (C * 3) ∧
      Flat.Runs (unitROM 0) (start () p)
        (finish (0 : Vec 2) 2 ([0, 1] : List (Fin 2))) (23 * (C * 3^2)) (C * 3) := by
  obtain ⟨C, hC, h⟩ := rom_runs 0
  refine ⟨C, hC, fun v hv => ?_⟩
  intro p z
  obtain ⟨_, _, _, _, run⟩ := h 2 p (fun _ => 1) (fun _ => true) (fun _ => zero_le_one)
  obtain ⟨_, ha, hm, _, _, hw, hu⟩ := run (fun _ => 1) (fun _ => zero_le_one)
  obtain ⟨_, _, hwRun⟩ := hw rfl rfl
  obtain ⟨_, _, huRun⟩ := hu rfl rfl rfl
  obtain ⟨hs, h₀, h₁⟩ := both_hits p (fun _ => 1) (fun _ => true) z.1 0 z.2
    (by simp [ballHit, p, hv]) (by simp [ballHit, p, hv]) ha (hm 0)
  change dist z.1 (-v) ≤ 1 at h₀
  change dist z.1 v ≤ 1 at h₁
  rw [dist_eq_norm, sub_neg_eq_add] at h₀
  rw [dist_eq_norm] at h₁
  have hx : z.1 = 0 := by
    have hpar := parallelogram_law_with_norm ℝ z.1 v
    rw [hv] at hpar
    have hsq : ‖z.1‖ ^ 2 ≤ 0 := by
      linarith [(sq_le_sq₀ (norm_nonneg _) zero_le_one).mpr h₀,
        (sq_le_sq₀ (norm_nonneg _) zero_le_one).mpr h₁]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _)))
  have hl : covered p z.1 = [0, 1] := by
    rw [hx, covered, show List.finRange 2 = [0, 1] by decide]
    simp [p, hv]
  rw [hl, hx, hs] at hwRun huRun
  exact ⟨Prod.ext hx hs, hl, hwRun, huRun⟩

/-- Coincident closed interior and exterior rows count together exactly
on their common boundary, including the singleton when the radius is zero. -/
theorem signed_boundary (d : ℕ) :
    ∃ C : ℕ, 0 < C ∧ ∀ (c : Vec (d+2)) (ρ : ℝ), 0 ≤ ρ →
      let p := fun _ : Fin 2 => c
      let r := fun _ : Fin 2 => ρ
      let s := ![true, false]
      let z := answer d p r s (fun _ => 1)
      dist z.1 c = ρ ∧ z.2 = 2 ∧ (List.finRange 2).filter (hits p r s z.1) = [0, 1] ∧
      Flat.Runs (signedROM d) (start () (fun i => (c, ρ, s i, (1 : ℝ))))
        (finish z.1 2 ([0, 1] : List (Fin 2))) (23 * (C * 3^(d+2))) (C * 3) := by
  obtain ⟨C, hC, h⟩ := rom_runs d
  refine ⟨C, hC, fun c ρ hρ => ?_⟩
  intro p r s z
  obtain ⟨_, _, _, _, run⟩ := h 2 p r s (fun _ => hρ)
  obtain ⟨_, ha, hm, _, hr, _, _⟩ := run (fun _ => 1) (fun _ => zero_le_one)
  let y := c + ρ • axis
  have hy : dist y c = ρ := by
    rw [dist_eq_norm, show y - c = ρ • axis by simp [y], norm_smul, axis_unit,
      mul_one, Real.norm_eq_abs, abs_of_nonneg hρ]
  obtain ⟨hs, h₀, h₁⟩ := both_hits p r s z.1 y z.2
    (by simp [ballHit, p, r, s, hy]) (by simp [ballHit, p, r, s, hy]) ha (hm y)
  have he : dist z.1 c = ρ := le_antisymm h₀ h₁
  have hl : (List.finRange 2).filter (hits p r s z.1) = [0, 1] := by
    rw [show List.finRange 2 = [0, 1] by decide]
    simp [hits, ballHit, p, r, s, he]
  rw [hl, hs] at hr
  exact ⟨he, hs, hl, hr⟩

/-- At zero weights the selected centre heads the geometric offer list
for every weight assignment. This is the script order, not a ROM trace order. -/
theorem zero_weights_first (d : ℕ) :
    ∃ C : ℕ, 0 < C ∧ ∀ (n : ℕ) (p : Fin n → Vec (d+2)),
      let Q := (place (List.finRange n) d p (fun _ => 1) (fun _ => true)).compile
      let z := answer d p (fun _ => 1) (fun _ => true) 0
      Q.run 0 0 (0, -1) = z ∧ z.2 = 0 ∧
      (∃ (g : (Fin n → ℝ) →ₗ[ℝ] ℝ) (u : List (Vec (d+2) × ((Fin n → ℝ) →ₗ[ℝ] ℝ))),
        ∀ w, ScoreBound.offers Q w 0 = (z.1, g w) :: u.map (fun q => (q.1, q.2 w))) ∧
      Flat.Runs (weightedROM d) (start () (fun i => (p i, (0 : ℝ))))
        (finish z.1 0 (covered p z.1)) (23 * (C * (n+1)^(d+2))) (C * (n+1)) := by
  obtain ⟨C, hC, h⟩ := rom_runs d
  refine ⟨C, hC, fun n p => ?_⟩
  intro Q z
  obtain ⟨L, _, _, hL, run⟩ := h n p (fun _ => 1) (fun _ => true) (fun _ => zero_le_one)
  obtain ⟨hQ, _, _, ⟨l, u, x, g, hsplit, hz, hl, _⟩, _, hw, _⟩ :=
    run (0 : Fin n → ℝ) (fun _ => le_rfl)
  obtain ⟨_, _, hr⟩ := hw rfl rfl
  rw [map_zero] at hz
  have hs : z.2 = 0 := congrArg Prod.snd hz
  have hempty : l = [] := by
    cases l with
    | nil => rfl
    | cons q l =>
      have hlt := hl q List.mem_cons_self
      rw [map_zero, hs] at hlt
      exact (lt_irrefl _ hlt).elim
  rw [hs] at hr
  refine ⟨hQ, hs, ⟨g, u, fun w => ?_⟩, hr⟩
  rw [show z.1 = x from congrArg Prod.fst hz, hL w, hsplit, hempty, List.nil_append,
    List.map_cons]

end MaxCover.GeneratedSpec
