import Lumii.Localize.Programs
import Lumii.ScoreBound.Ordered

/-!
Both flat programs agree with the first maximizing offer in a single
geometry-dependent order. The schedule and the machine have separate
cost bounds: only the machine pays for sorting.
-/

open Lumii.Driver Lumii.Driver.Addressed Lumii.Driver.Addressed.Primitive Lumii.ScoreBound
namespace Lumii.Localize

def weightedROM (d : ℕ) : Flat.ROM := Flat.flatten (Primitive.compile (weightedProgram d))

def unitROM (d : ℕ) : Flat.ROM := Flat.flatten (Primitive.compile (unitProgram d))

theorem rom_runs (d : ℕ) :
    ∃ C : ℕ, 0 < C ∧ ∀ (n : ℕ) (p : Fin n → Point (d+2)),
      let Q := script d p (List.finRange n)
      ∃ L : List (Point (d+2) × ((Fin n → ℝ) →ₗ[ℝ] ℝ)),
        L.length ≤ Q.cost ∧ Q.cost ≤ C * (1 + n + count p) ∧
        (∀ w, offers Q w 0 = L.map (fun q => (q.1,q.2 w))) ∧
        ∀ (w : Fin n → ℝ), (∀ i, 0 ≤ w i) →
          let z := result d p w (List.finRange n)
          Q.run w 0 (0,-1) = z ∧ z.2 = weight p w z.1 ∧ (∀ y, weight p w y ≤ z.2) ∧
          (∃ l u : List (Point (d+2) × ((Fin n → ℝ) →ₗ[ℝ] ℝ)), ∃ x g,
            L = l ++ (x,g) :: u ∧ z = (x,g w) ∧
            (∀ q ∈ l, q.2 w < z.2) ∧ (∀ q ∈ u, q.2 w ≤ z.2)) ∧
          Flat.Runs (weightedROM d) (start () (fun i => (p i,w i)))
            (finish z.1 z.2 (covered p z.1)) (23 * (C * (sorting n + count p))) (C * (n+1)) ∧
          (w = (fun _ => 1) →
            z.2 = ((covered p z.1).length : ℝ) ∧ (∀ y, ((covered p y).length : ℝ) ≤ z.2) ∧
            Flat.Runs (unitROM d) (start () p) (finish z.1 z.2 (covered p z.1))
              (23 * (C * (sorting n + count p))) (C * (n+1))) := by
  obtain ⟨A,hA,hW⟩ := weighted_run d
  obtain ⟨B,_,hU⟩ := unit_run d
  obtain ⟨K,_,hk⟩ := schedule_bound d
  let C := A+B+K
  have ha : A ≤ C := by omega
  have hb : B ≤ C := by omega
  have hK : K ≤ C := by omega
  refine ⟨C,hA.trans_le ha,fun n p => ?_⟩
  intro Q
  have hcost := hk p (List.finRange n) (List.nodup_finRange n)
  rw [Fintype.card_fin] at hcost
  obtain ⟨L,hLen,hL,hfirst⟩ := ordered_offers Q
  refine ⟨L,hLen,hcost.trans (Nat.mul_le_mul_right _ hK),hL,fun w hw => ?_⟩
  intro z
  have hz : Q.run w 0 (0,-1) = z := script_run d p w hw _
  obtain ⟨he,hopt,hs⟩ := hW n p w hw
  refine ⟨hz,he,hopt,?_,Build.compiled_le hs ha,?_⟩
  · have hpos : 0 ≤ z.2 := by
      rw [he,weight]
      exact Finset.sum_nonneg fun i _ => by split <;> simp [hw]
    have first := (hfirst w (0,-1)).2
    rw [hz] at first
    exact first (neg_one_lt_zero.trans_le hpos)
  · rintro rfl
    obtain ⟨hc,hm,hu⟩ := hU n p
    exact ⟨hc,hm,Build.compiled_le hu hb⟩

theorem unit_rom (d : ℕ) :
    ∃ C : ℕ, 0 < C ∧ ∀ (n : ℕ) (p : Fin n → Point (d+2)),
      let z := result d p (fun _ => 1) (List.finRange n)
      z.2 = ((covered p z.1).length : ℝ) ∧
      (∀ y, (covered p y).length ≤ (covered p z.1).length) ∧
      Flat.Runs (unitROM d) (start () p)
        (finish z.1 ((covered p z.1).length : ℝ) (covered p z.1))
        (23 * (C * (sorting n + count p))) (C * (n+1)) := by
  obtain ⟨C,hC,h⟩ := rom_runs d
  refine ⟨C,hC,fun n p => ?_⟩
  obtain ⟨_,_,_,_,run⟩ := h n p
  obtain ⟨_,_,_,_,_,hu⟩ := run (fun _ => 1) (fun _ => zero_le_one)
  obtain ⟨he,hm,hr⟩ := hu rfl
  rw [he] at hm hr
  exact ⟨he,fun y => Nat.cast_le.mp (hm y),hr⟩

end Lumii.Localize
