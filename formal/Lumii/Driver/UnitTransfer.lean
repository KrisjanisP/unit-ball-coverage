import Lumii.Driver.Transfer
import Lumii.Driver.Incidence

/-!
Use the same unweighted and weighted site tapes as the direct solver.
The unweighted interface also composes with the rational encoding of
integer point-hyperplane incidence.
-/

open Lumii.Reduction Lumii.PlaneCut.Ram.Scan

namespace Lumii.Driver
noncomputable section
open scoped Classical

def planarTime (D : ℕ) (T : ℕ → ℕ) (n : ℕ) := (T (n*2) + sortCost n) * (n+1)^(D-2)

theorem planarTime_linear (D : ℕ) (T : ℕ → ℕ) (n : ℕ) : n+1 ≤ planarTime D T n := by
  have hs : n+1 ≤ sortCost n := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  unfold planarTime
  exact (hs.trans (Nat.le_add_left _ _)).trans (Nat.le_mul_of_pos_right _ (by positivity))

variable {D : ℕ} {P : Machine} {T S : ℕ → ℕ}

private theorem sites_transfer {X B : Type} [Pack B] {m : X → ℕ}
    (hD : 2 ≤ D) (hP : CircleOracle P T S)
    (b : (x : X) → Fin (m x) → B) (p : (x : X) → Fin (m x) → Vec D)
    (w : (x : X) → Fin (m x) → ℝ) (hw : ∀ x i, 0 ≤ w x i)
    (hp : Circuit (fun t : Σ x, Fin (m x) => b t.1 t.2) (fun t => p t.1 t.2))
    (hc : Circuit (fun t : Σ x, Fin (m x) => b t.1 t.2) (fun t => w t.1 t.2)) :
    ∃ (M : Machine) (C : ℕ), 0 < C ∧ ∀ x, ∃ y : Vec D,
      (∀ z, weight (p x) (w x) z ≤ weight (p x) (w x) y) ∧
      RunsOn M (start () (b x)) (finish y (weight (p x) (w x) y) (covered (p x) y))
        (C * planarTime D T (m x)) (S (m x*2) + C * (m x+1)) := by
  let view := fun t : Σ x, Fin (m x) => ((),b t.1 t.2)
  have i := (Circuit.refl view).snd
  let c (x : X) (j : Fin (m x)) := (p x j,(1:ℝ),true,w x j)
  have pre := prepare (n := m) (a := blank X) (b := b) (c := c)
    ((i.trans hp).pair ((Circuit.one view).pair ((Circuit.bool view true).pair (i.trans hc))))
  obtain ⟨E,k,_,hE⟩ := pre.machine
  obtain ⟨Q,d,_,hQ⟩ := signed_transfer D hD @hP
  obtain ⟨M,hM⟩ := compose E Q
  refine ⟨M,k+d+62,by omega,fun x => ?_⟩
  obtain ⟨y,hopt,hrun⟩ := hQ (m x) (p x) (fun _ => 1) (fun _ => true) (w x)
    (fun _ => zero_le_one) (hw x)
  have he : balls (p x) (fun _ => 1) (fun _ => true) (w x) = weight (p x) (w x) := by
    funext z
    simp [weight,balls,ballHit]
  have hf : (List.finRange (m x)).filter (hits (p x) (fun _ => 1) (fun _ => true) y) =
      covered (p x) y := by unfold hits covered; congr 1
  rw [he] at hopt
  rw [he,hf] at hrun
  have enc : RunsOn E (start () (b x)) (start () (c x)) (k*(m x+1)) (k*(m x+1)) := by
    simpa only [layout,frame,start,blank,order,tape,List.length_map,List.length_finRange,
      List.append_nil,pow_one] using hE x
  refine ⟨y,hopt,(hM enc hrun).mono ?_ ?_⟩
  · have hl := planarTime_linear D T (m x)
    have := Nat.mul_le_mul_left k hl
    change _ + d * planarTime D T (m x) + 62 ≤ _
    simp only [Nat.add_mul]
    omega
  · simp only [Nat.add_mul]
    omega

private structure WeightedSites (D : ℕ) where
  m : ℕ
  p : Fin m → Vec D
  w : Fin m → ℝ
  hw : ∀ i, 0 ≤ w i

theorem weighted_transfer (hD : 2 ≤ D) (hP : CircleOracle P T S) :
    ∃ (M : Machine) (C : ℕ), 0 < C ∧
      ∀ (n : ℕ) (p : Fin n → Vec D) (w : Fin n → ℝ), (∀ i, 0 ≤ w i) →
        ∃ x : Vec D, (∀ y, weight p w y ≤ weight p w x) ∧
          RunsOn M (start () (fun i => (p i,w i))) (finish x (weight p w x) (covered p x))
            (C * planarTime D T n) (S (n*2) + C * (n+1)) := by
  let X := WeightedSites D
  let b (x : X) (i : Fin x.m) := (x.p i,x.w i)
  have j := Circuit.refl (fun t : Σ x : X, Fin x.m => b t.1 t.2)
  obtain ⟨M,C,hC,h⟩ := sites_transfer (m := fun x : X => x.m) hD @hP b
    (fun x => x.p) (fun x => x.w) (fun x => x.hw) j.fst j.snd
  exact ⟨M,C,hC,fun n p w hw => h ⟨n,p,w,hw⟩⟩

theorem unit_transfer (hD : 2 ≤ D) (hP : CircleOracle P T S) :
    ∃ (M : Machine) (C : ℕ), 0 < C ∧ ∀ (n : ℕ) (p : Fin n → Vec D),
      ∃ x : Vec D, (∀ y, (covered p y).length ≤ (covered p x).length) ∧
        RunsOn M (start () p) (finish x ((covered p x).length:ℝ) (covered p x))
          (C * planarTime D T n) (S (n*2) + C * (n+1)) := by
  let X := Σ n : ℕ, Fin n → Vec D
  let view := fun t : Σ x : X, Fin x.1 => t.1.2 t.2
  obtain ⟨M,C,hC,h⟩ := sites_transfer (m := fun x : X => x.1) hD @hP
    (fun x => x.2) (fun x => x.2) (fun _ _ => 1) (fun _ _ => zero_le_one)
    (Circuit.refl view) (Circuit.one view)
  refine ⟨M,C,hC,fun n p => ?_⟩
  obtain ⟨x,hm,ho⟩ := h ⟨n,p⟩
  simp only [weight_one,Nat.cast_le] at hm ho
  exact ⟨x,hm,ho⟩

theorem circle_incidence (hD : 2 ≤ D) (hP : CircleOracle P T S) :
    ∃ (M : Machine) (C : ℕ), 0 < C ∧
      ∀ (n : ℕ) (p : Fin n → Fin D → ℤ), Function.Injective p →
        ∃ (L : List ℝ) (b : Bool), result p L b ∧
          RunsOn M (start () (points p)) (incidenceOutput p L b)
            (C * planarTime D T (n*2)) (S (n*4) + C * (n+1)) := by
  obtain ⟨Q,K,_,hQ⟩ := unit_transfer hD @hP
  have hs : RationalSolver D Q (fun n => K * planarTime D T n)
      (fun n => S (n*2) + K * (n+1)) := fun n p _ _ => hQ n p
  obtain ⟨M,c,hc,hM⟩ := speedup hD hs
  refine ⟨M,K*2+c,by omega,fun n p hp => ?_⟩
  obtain ⟨L,b,hres,hrun⟩ := hM n p hp
  have h1 : n * 2 + 1 ≤ 2 * (n + 1) := by omega
  have h2 : n + 1 ≤ planarTime D T (n*2) :=
    (by omega : n + 1 ≤ n * 2 + 1).trans (planarTime_linear D T (n*2))
  have h4 : n * 4 = n * 2 * 2 := by omega
  refine ⟨L,b,hres,hrun.mono ?_ ?_⟩
  · rw [Nat.add_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ (by omega : K ≤ K * 2))
      (Nat.mul_le_mul_left c h2)
  · rw [h4,Nat.add_mul,← Nat.add_assoc,Nat.mul_assoc K]
    exact Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left K h1) _) le_rfl

end
end Lumii.Driver
