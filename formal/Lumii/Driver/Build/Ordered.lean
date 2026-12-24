import Lumii.Driver.Build.ROM
import Lumii.Reduction.Schedule
import Lumii.ScoreBound.Ordered

/-!
The geometry fixes the offer order of the compiled weight script. The ROMs
agree with its first maximizing offer, without a claim about their trace order.
-/

open Lumii.Driver.Addressed.Primitive Lumii.Reduction

namespace Lumii.Driver.Build

theorem rom_runs (d : ℕ) :
    ∃ C : ℕ, 0 < C ∧ ∀ (n : ℕ) (p : Fin n → Vec (d+2)) (r : Fin n → ℝ)
      (s : Fin n → Bool), (∀ i, 0 ≤ r i) →
      let Q := (place (List.finRange n) d p r s).compile
      ∃ L : List (Vec (d+2) × ((Fin n → ℝ) →ₗ[ℝ] ℝ)),
        L.length ≤ Q.cost ∧ Q.cost ≤ C * (n+1)^(d+2) ∧
        (∀ w, ScoreBound.offers Q w 0 = L.map (fun q => (q.1,q.2 w))) ∧
        ∀ (w : Fin n → ℝ), (∀ i, 0 ≤ w i) →
          let z := answer d p r s w
          Q.run w 0 (0,-1) = z ∧ z.2 = balls p r s w z.1 ∧ (∀ y, balls p r s w y ≤ z.2) ∧
          (∃ l u : List (Vec (d+2) × ((Fin n → ℝ) →ₗ[ℝ] ℝ)), ∃ x g,
            L = l ++ (x,g) :: u ∧ z = (x,g w) ∧
            (∀ q ∈ l, q.2 w < z.2) ∧ (∀ q ∈ u, q.2 w ≤ z.2)) ∧
          Flat.Runs (signedROM d) (start () (fun i => (p i,r i,s i,w i)))
            (finish z.1 z.2 ((List.finRange n).filter (hits p r s z.1)))
            (23 * (C * (n+1)^(d+2))) (C * (n+1)) ∧
          (r = (fun _ => 1) → s = (fun _ => true) →
            z.2 = weight p w z.1 ∧ (∀ y, weight p w y ≤ z.2) ∧
            Flat.Runs (weightedROM d) (start () (fun i => (p i,w i))) (finish z.1 z.2 (covered p z.1))
              (23 * (C * (n+1)^(d+2))) (C * (n+1))) ∧
          (r = (fun _ => 1) → s = (fun _ => true) → w = (fun _ => 1) →
            z.2 = ((covered p z.1).length : ℝ) ∧ (∀ y, ((covered p y).length : ℝ) ≤ z.2) ∧
            Flat.Runs (unitROM d) (start () p) (finish z.1 z.2 (covered p z.1))
              (23 * (C * (n+1)^(d+2))) (C * (n+1))) := by
  obtain ⟨A,hA,hS⟩ := signed_run d
  obtain ⟨B,_,hW⟩ := weighted_run d
  obtain ⟨D,_,hU⟩ := unit_run d
  obtain ⟨N,hN⟩ := exists_nat_ge ((WeightScript.planFactor+8) * ((4+3*d : ℕ) : ℝ))
  let C := A+B+D+N
  have ha : A ≤ C := by omega
  have hb : B ≤ C := by omega
  have hd : D ≤ C := by omega
  have hn : N ≤ C := by omega
  refine ⟨C,hA.trans_le ha,fun n p r s hr => ?_⟩
  intro Q
  obtain ⟨hcost,hQ⟩ := placement_schedule (List.finRange n) (by simp)
    (fun i => List.mem_finRange i) d p r s hr
  rw [Fintype.card_fin] at hcost
  have hreal : (Q.cost : ℝ) ≤ ((N * (n+1)^(d+2) : ℕ) : ℝ) := by
    push_cast
    exact hcost.trans (mul_le_mul_of_nonneg_right hN (by positivity))
  have hnat : Q.cost ≤ N * (n+1)^(d+2) := by exact_mod_cast hreal
  obtain ⟨L,hLen,hL,hfirst⟩ := ScoreBound.ordered_offers Q
  refine ⟨L,hLen,hnat.trans (Nat.mul_le_mul_right _ hn),hL,fun w hw => ?_⟩
  intro z
  have hz : Q.run w 0 (0,-1) = z := hQ w hw
  obtain ⟨he,hopt,hs⟩ := hS n p r s w hr hw
  refine ⟨hz,he,hopt,?_,compiled_le hs ha,?_,?_⟩
  · have hpos : 0 ≤ z.2 := (balls_nonneg p r s hw z.1).trans he.ge
    have first := (hfirst w (0,-1)).2
    rw [hz] at first
    exact first (neg_one_lt_zero.trans_le hpos)
  · intro er es
    subst r s
    obtain ⟨hwgt,hm,hwrun⟩ := hW n p w hw
    exact ⟨hwgt,hm,compiled_le hwrun hb⟩
  · intro er es ew
    subst r s w
    obtain ⟨hc,hm,hurun⟩ := hU n p
    exact ⟨hc,hm,compiled_le hurun hd⟩

theorem unit_rom (d : ℕ) :
    ∃ C : ℕ, 0 < C ∧ ∀ (n : ℕ) (p : Fin n → Vec (d+2)),
      let z := answer d p (fun _ => 1) (fun _ => true) (fun _ => 1)
      z.2 = ((covered p z.1).length : ℝ) ∧
      (∀ y, (covered p y).length ≤ (covered p z.1).length) ∧
      Flat.Runs (unitROM d) (start () p)
        (finish z.1 ((covered p z.1).length : ℝ) (covered p z.1))
        (23 * (C * (n+1)^(d+2))) (C * (n+1)) := by
  obtain ⟨C,hC,h⟩ := rom_runs d
  refine ⟨C,hC,fun n p => ?_⟩
  obtain ⟨_,_,_,_,run⟩ := h n p (fun _ => 1) (fun _ => true) (fun _ => zero_le_one)
  obtain ⟨_,_,_,_,_,_,hu⟩ := run (fun _ => 1) (fun _ => zero_le_one)
  obtain ⟨he,hm,hr⟩ := hu rfl rfl rfl
  rw [he] at hm hr
  exact ⟨he,fun y => Nat.cast_le.mp (hm y),hr⟩

end Lumii.Driver.Build
