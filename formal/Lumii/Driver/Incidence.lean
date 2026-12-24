import Lumii.Driver.Pipeline
import Lumii.Driver.Recover

/-!
The full placement interface retains a certificate: a source
index belongs to the recovered subset just when both labels occur.
-/

open Lumii.PlaneCut.Ram.Scan Lumii.PlaneCut.Ram.Rewrite Lumii.Reduction

namespace Lumii.Driver
noncomputable section

variable {D n : ℕ}

def RationalSolver (D : ℕ) (P : Machine) (T S : ℕ → ℕ) : Prop :=
  ∀ (n : ℕ) (p : Fin n → Vec D), Function.Injective p →
    (∀ i j, ∃ t : ℚ, p i j = (t:ℝ)) →
    ∃ x : Vec D, (∀ y, (covered p y).length ≤ (covered p x).length) ∧
      RunsOn P (start () p) (finish x ((covered p x).length:ℝ) (covered p x)) (T n) (S n)

theorem covered_sorted (p : Fin n → Vec D) (x : Vec D) :
    ((covered p x).map (fun i => (i.val:ℝ))).Pairwise (· < ·) := by
  rw [List.pairwise_map]
  simp only [Nat.cast_lt, ← Fin.lt_def]
  exact (List.sortedLT_finRange n).pairwise.filter _

def result (p : Fin n → Fin D → ℤ) (L : List ℝ) (b : Bool) : Prop :=
  decision p b ∧ L.Pairwise (· < ·) ∧ (paired n L).card = Lens.incidence p ∧
    Lens.coplanar p (paired n L)

/-- Time and live storage both increase by at most a linear additive term.
Neither bound needs to be monotone. -/
theorem speedup (hd : 2 ≤ D) {P : Machine} {T S : ℕ → ℕ} (hp : RationalSolver D P T S) :
    ∃ (M : Machine) (C : ℕ), 0 < C ∧
      ∀ (n : ℕ) (p : Fin n → Fin D → ℤ), Function.Injective p →
        ∃ (L : List ℝ) (b : Bool), result p L b ∧
          RunsOn M (start () (points p)) (incidenceOutput p L b)
            (T (n*2)+C*(n+1)) (S (n*2)+C*(n+1)) := by
  obtain ⟨M,C,hC,h⟩ := reduction_pipeline hd (Vec D) P
  refine ⟨M,C,hC,fun n p hin => ?_⟩
  obtain ⟨inj,rat,use⟩ := h n p hin
  obtain ⟨x,opt,run⟩ := hp (n*2) _ inj rat
  let L := (covered (encoded hd p) x).map (fun i => (i.val:ℝ))
  obtain ⟨b,hb,hr⟩ := use x x L (T (n*2)) (S (n*2)) opt (by
    simpa only [finish,words_prod,words_vec,words_real,L] using run)
  exact ⟨L,b,⟨hb,covered_sorted _ _,paired_optimal hd p hin x opt⟩,hr⟩

theorem incidence_machine (D : ℕ) (hd : 2 ≤ D) :
    ∃ (M : Machine) (C : ℕ), 0 < C ∧
      ∀ (n : ℕ) (p : Fin n → Fin D → ℤ), Function.Injective p →
        ∃ (L : List ℝ) (b : Bool), result p L b ∧
          RunsOn M (start () (points p)) (incidenceOutput p L b)
            (C * (n + 1) ^ D) (C * (n + 1)) := by
  obtain ⟨P, C₁, _, hP⟩ := unit_ball_machine D hd
  have hs : RationalSolver D P (fun n => C₁ * (n + 1) ^ D) (fun n => C₁ * (n + 1)) :=
    fun n p _ _ => hP n p
  obtain ⟨M, C₂, hC₂, hM⟩ := speedup hd hs
  refine ⟨M, C₁ * 2 ^ D + C₂, by omega, fun n p hp => ?_⟩
  obtain ⟨L, b, hres, hrun⟩ := hM n p hp
  have h1 : n * 2 + 1 ≤ 2 * (n + 1) := by omega
  have h2 : (n * 2 + 1) ^ D ≤ 2 ^ D * (n + 1) ^ D := by
    rw [← Nat.mul_pow]
    exact Nat.pow_le_pow_left h1 D
  have h3 : n + 1 ≤ (n + 1) ^ D := Nat.le_pow (by omega)
  have h4 : 2 ≤ 2 ^ D := Nat.le_pow (by omega)
  refine ⟨L, b, hres, hrun.mono ?_ ?_⟩
  · rw [Nat.add_mul, Nat.mul_assoc]
    exact Nat.add_le_add (Nat.mul_le_mul_left C₁ h2) (Nat.mul_le_mul_left C₂ h3)
  · rw [Nat.add_mul, Nat.mul_assoc]
    exact Nat.add_le_add (Nat.mul_le_mul_left C₁ (h1.trans (Nat.mul_le_mul_right _ h4))) le_rfl

end
end Lumii.Driver
