import Lumii.Driver.Solver

/-!
The two unit-ball interfaces take the site coordinates, with
one extra field in the weighted version. The output list includes every
covered label, including zero-weight labels and repeated coordinates.
-/

open Lumii.PlaneCut.Ram.Scan Lumii.Reduction

namespace Lumii.Driver
noncomputable section
open scoped Classical

variable {D n : ℕ}

def covered (p : Fin n → Vec D) (x : Vec D) :=
  (List.finRange n).filter (fun i => decide (dist x (p i) ≤ 1))

theorem mem_covered (p : Fin n → Vec D) (x : Vec D) (i : Fin n) :
    i ∈ covered p x ↔ dist x (p i) ≤ 1 := by simp [covered]

theorem covered_nodup (p : Fin n → Vec D) (x : Vec D) : (covered p x).Nodup :=
  (List.nodup_finRange n).filter _

def weight (p : Fin n → Vec D) (w : Fin n → ℝ) (x : Vec D) :=
  ∑ i, if dist x (p i) ≤ 1 then w i else 0

theorem weight_one (p : Fin n → Vec D) (x : Vec D) :
    weight p (fun _ => 1) x = ((covered p x).length : ℝ) := by
  have he : (covered p x).toFinset = Finset.univ.filter (fun i => dist x (p i) ≤ 1) := by
    ext i
    simp [mem_covered]
  rw [weight,← Finset.sum_filter,← he,Finset.sum_const, nsmul_eq_mul, mul_one,
    List.toFinset_card_of_nodup (covered_nodup p x)]

private theorem direct {X B : Type} [Pack B] {m : X → ℕ} (d : ℕ)
    (b : (x : X) → Fin (m x) → B) (p : (x : X) → Fin (m x) → Vec (d+2))
    (w : (x : X) → Fin (m x) → ℝ) (hw : ∀ x i, 0 ≤ w x i)
    (hp : Circuit (fun t : Σ x, Fin (m x) => b t.1 t.2) (fun t => p t.1 t.2))
    (hc : Circuit (fun t : Σ x, Fin (m x) => b t.1 t.2) (fun t => w t.1 t.2)) :
    ∃ (M : Machine) (C : ℕ), 0 < C ∧ ∀ x, ∃ y : Vec (d+2),
      (∀ z, weight (p x) (w x) z ≤ weight (p x) (w x) y) ∧
      RunsOn M (start () (b x)) (finish y (weight (p x) (w x) y) (covered (p x) y))
        (C * (m x+1)^(d+2)) (C * (m x+1)) := by
  let view := fun t : Σ x, Fin (m x) => ((),b t.1 t.2)
  have i := (Circuit.refl view).snd
  obtain ⟨M,C,hC,h⟩ := compile (n := m) d (blank X) b p (fun _ _ => 1)
    (fun _ _ => true) w hw ((i.trans hp).pair ((Circuit.one view).pair
      ((Circuit.bool view true).pair (i.trans hc))))
  refine ⟨M,C,hC,fun x => ?_⟩
  let y := answer d (p x) (fun _ => 1) (fun _ => true) (w x)
  have he : (balls (p x) (fun _ => 1) (fun _ => true) (w x)) = weight (p x) (w x) := by
    funext z
    simp [weight,balls,ballHit]
  have hf : (List.finRange (m x)).filter (hits (p x) (fun _ => 1) (fun _ => true) y.1) =
      covered (p x) y.1 := by
    unfold hits covered
    congr 1
  have hspec : y.2 = weight (p x) (w x) y.1 ∧ ∀ z, weight (p x) (w x) z ≤ y.2 := by
    rw [← he]
    exact answer_spec _ _ _ _ _ (fun _ => zero_le_one) (hw x)
  refine ⟨y.1,fun z => (hspec.2 z).trans hspec.1.le,?_⟩
  rw [← hspec.1,← hf]
  exact h x

private structure Weighted (D : ℕ) where
  m : ℕ
  p : Fin m → Vec D
  w : Fin m → ℝ
  hw : ∀ i, 0 ≤ w i

theorem weighted_unit_ball_machine (D : ℕ) (hD : 2 ≤ D) :
    ∃ (M : Machine) (C : ℕ), 0 < C ∧
      ∀ (n : ℕ) (p : Fin n → Vec D) (w : Fin n → ℝ), (∀ i, 0 ≤ w i) →
        ∃ x : Vec D, (∀ y, weight p w y ≤ weight p w x) ∧
          RunsOn M (start () (fun i => (p i,w i))) (finish x (weight p w x) (covered p x))
            (C * (n+1)^D) (C * (n+1)) := by
  obtain ⟨d,rfl⟩ : ∃ d, D = d+2 := ⟨D-2,by omega⟩
  let X := Weighted (d+2)
  let b (x : X) (i : Fin x.m) := (x.p i,x.w i)
  have j := Circuit.refl (fun t : Σ x : X, Fin x.m => b t.1 t.2)
  obtain ⟨M,C,hC,h⟩ := direct (m := fun x : X => x.m) d b (fun x => x.p)
    (fun x => x.w) (fun x => x.hw) j.fst j.snd
  exact ⟨M,C,hC,fun n p w hw => h ⟨n,p,w,hw⟩⟩

theorem unit_ball_machine (D : ℕ) (hD : 2 ≤ D) :
    ∃ (M : Machine) (C : ℕ), 0 < C ∧
      ∀ (n : ℕ) (p : Fin n → Vec D), ∃ x : Vec D,
        (∀ y, (covered p y).length ≤ (covered p x).length) ∧
          RunsOn M (start () p) (finish x ((covered p x).length:ℝ) (covered p x))
            (C * (n+1)^D) (C * (n+1)) := by
  obtain ⟨d,rfl⟩ : ∃ d, D = d+2 := ⟨D-2,by omega⟩
  let X := Σ n : ℕ, Fin n → Vec (d+2)
  let view := fun t : Σ x : X, Fin x.1 => t.1.2 t.2
  obtain ⟨M,C,hC,h⟩ := direct (m := fun x : X => x.1) d (fun x => x.2)
    (fun x => x.2) (fun _ _ => 1) (fun _ _ => zero_le_one) (Circuit.refl view) (Circuit.one view)
  refine ⟨M,C,hC,fun n p => ?_⟩
  obtain ⟨x,hm,ho⟩ := h ⟨n,p⟩
  simp only [weight_one,Nat.cast_le] at hm ho
  exact ⟨x,hm,ho⟩

end
end Lumii.Driver
