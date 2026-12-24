import Lumii.Driver.Matches
import Lumii.Driver.Indexed
import Lumii.Driver.CountAdapter

/-! Linear-time conversion from votes to matched point clouds, and a
cubic-time linear-space machine witnessing `MatchCount`. -/

open Lumii.SphereChart Lumii.PlaneCut.Ram.Scan

namespace Lumii.Driver.Consensus
noncomputable section

theorem match_encoder :
    ∃ (M : Machine) (C : ℕ), 0 < C ∧ ∀ (n : ℕ) (v : Fin n → Space),
      RunsOn M (start () v) (start () (fun i => (source v i, target v i)))
        (C * (n + 1)) (C * (n + 1)) := by
  let X := Σ n : ℕ, Fin n → Space
  let view := fun t : Σ x : X, Fin x.1 => (spacing t.1.2, t.1.2 t.2, (t.2.val : ℝ))
  have i := Circuit.refl view
  have hL := i.fst
  have hv := i.snd.fst
  have hx := i.snd.snd
  have hx3 : Circuit view (fun t => (t.2.val : ℝ) ^ 3) :=
    (hx.sq.mul hx).congr fun t => (pow_succ (t.2.val : ℝ) 2).symm
  have hs : Circuit view (fun t => source t.1.2 t.2) := by
    apply Circuit.vec.mpr
    intro j
    fin_cases j
    · exact hL.mul hx
    · exact hL.mul hx.sq
    · exact hL.mul hx3
  have build := indexed (n := fun x : X => x.1) (a := fun x => spacing x.2)
    (b := fun x => x.2) (c := fun x j => (source x.2 j, target x.2 j))
    (hs.pair (hs.vadd hv))
  obtain ⟨M, C, hC, h⟩ :=
    ((spacing_flow (n := fun x : X => x.1) (fun x => x.2)).seq build).machine
  refine ⟨M, C, hC, fun n v => ?_⟩
  simpa only [layout, frame, start, blank, order, tape, List.length_map, List.length_finRange,
    List.append_nil, pow_one] using h ⟨n, v⟩

theorem match_count_machine :
    ∃ (M : Machine) (C : ℕ), 0 < C ∧
      MatchCount M (fun n => C * (n + 1) ^ 3) (fun n => C * (n + 1)) := by
  let X := Σ n : ℕ, Fin n → Space × Space
  have i := Circuit.refl (fun t : Σ x : X, Fin x.1 => (blank X t.1, t.1.2 t.2))
  have prep := prepare (n := fun x : X => x.1) (a := blank X) (b := fun x => x.2)
    (c := fun x j => (x.2 j).2 - (x.2 j).1) (i.snd.snd.vsub i.snd.fst)
  obtain ⟨E, C₁, _, hE⟩ := prep.machine
  obtain ⟨P, C₂, _, hP⟩ := all_counts 3 (by decide)
  obtain ⟨M, hM⟩ := compose E P
  refine ⟨M, C₁ + C₂ + 62, by omega, fun n p q _ _ => ?_⟩
  have he : RunsOn E (start () (fun j => (p j, q j))) (start () (fun j => q j - p j))
      (C₁ * (n + 1)) (C₁ * (n + 1)) := by
    simpa only [layout, frame, start, blank, order, tape, List.length_map, List.length_finRange,
      List.append_nil, pow_one] using hE ⟨n, fun j => (p j, q j)⟩
  obtain ⟨t, opt, run⟩ := hP n (fun j => q j - p j)
  have hpow : n + 1 ≤ (n + 1) ^ 3 := Nat.le_pow (by omega)
  have ht := Nat.mul_le_mul_left C₁ hpow
  refine ⟨t, fun y => by simpa only [matched_votes] using opt y, ?_⟩
  rw [matched_votes]
  refine (hM he run).mono ?_ ?_ <;> simp only [Nat.add_mul] <;> omega

end
end Lumii.Driver.Consensus
