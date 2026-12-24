import Lumii.Driver.Unpaired
import Lumii.Driver.MatchTransfer

/-! Translation-only interfaces. The output is any real translation
attaining the optimum; no score or matching is returned. -/

open Lumii.SphereChart Lumii.PlaneCut.Ram.Scan

namespace Lumii.Driver.Consensus
noncomputable section

def PrescribedLocation (P : Machine) (T S : ℕ → ℕ) : Prop :=
  ∀ (n : ℕ) (p q : Fin n → Space), StrictCloud p → StrictCloud q →
    ∃ t : Space, (∀ y, (matched p q y).length ≤ (matched p q t).length) ∧
      RunsOn P (start () (fun i => (p i,q i))) ⟨words t,[],[],[]⟩ (T n) (S n)

def UnpairedLocation (P : Machine) (T S : ℕ → ℕ) : Prop :=
  ∀ (n : ℕ) (p q : Fin n → Space), StrictCloud p → StrictCloud q →
    ∃ t : Space, (∃ J, MatchingAt p q t J ∧ ∀ y K, MatchingAt p q y K → K.card ≤ J.card) ∧
      RunsOn P (start () (fun i => (p i,q i))) ⟨words t,[],[],[]⟩ (T n) (S n)

def RegistrationLocation (P : Machine) (T S : ℕ → ℕ) : Prop :=
  PrescribedLocation P T S ∨ UnpairedLocation P T S

theorem prescribed_location_machine :
    ∃ (M : Machine) (C : ℕ), 0 < C ∧
      PrescribedLocation M (fun n => C * (n + 1)^3) (fun n => C * (n + 1)) := by
  let X := Σ n : ℕ, Fin n → Space × Space
  have i := Circuit.refl (fun t : Σ x : X, Fin x.1 => (blank X t.1, t.1.2 t.2))
  have prep := prepare (n := fun x : X => x.1) (a := blank X) (b := fun x => x.2)
    (c := fun x j => (x.2 j).2 - (x.2 j).1) (i.snd.snd.vsub i.snd.fst)
  obtain ⟨E, C₁, _, hE⟩ := prep.machine
  obtain ⟨P, C₂, _, hP⟩ := unit_ball_machine 3 (by decide)
  obtain ⟨A,k,_,hA⟩ := keep_location 3
  obtain ⟨M,hM⟩ := compose E (close ((call P).seq A))
  refine ⟨M,C₁+C₂+k+62,by omega,fun n p q _ _ => ?_⟩
  let v : Fin n → Space := fun j => q j - p j
  have he : RunsOn E (start () (fun j => (p j, q j))) (start () v)
      (C₁ * (n + 1)) (C₁ * (n + 1)) := by
    simpa only [layout, frame, start, blank, order, tape, List.length_map, List.length_finRange,
      List.append_nil, pow_one, v] using hE ⟨n, fun j => (p j, q j)⟩
  obtain ⟨t, opt, run⟩ := hP n v
  refine ⟨t, fun y => by simpa only [matched_votes, v] using opt y, ?_⟩
  have hr := hM he (hA P v t _ _ run)
  have hp : n + 1 ≤ (n + 1)^3 := Nat.le_pow (by decide)
  have he' := Nat.mul_le_mul_left C₁ hp
  have hk := Nat.mul_le_mul_left k hp
  refine hr.mono ?_ ?_ <;> simp only [Nat.add_mul] <;> omega

private structure LocationClouds where
  n : ℕ
  p : Fin n → Space
  q : Fin n → Space

theorem unpaired_location_machine :
    ∃ (M : Machine) (C : ℕ), 0 < C ∧
      UnpairedLocation M (fun n => C * (n + 1)^4) (fun n => C * (n + 1)) := by
  let result (x : LocationClouds) := matchResult x.p x.q
  let records (x : LocationClouds) := numbered x.p x.q
  let S := tape (order LocationClouds.n) records
  let centre (x : LocationClouds) := (result x).1
  have first := match_search (n := LocationClouds.n) LocationClouds.p LocationClouds.q
  have get : Flow 1 LocationClouds.n (layout result S) (layout centre S) :=
    Flow.congr ((Circuit.refl result).fst.compute S 1) (by simp [S,len,order])
      (fun _ _ => rfl) (fun _ _ => rfl)
  have drop := labels (n := LocationClouds.n) centre records (fun _ _ => false)
    (Circuit.bool _ false)
  obtain ⟨M,C,hC,h⟩ := (first.seq ((get.seq drop).weaken (by decide))).machine
  refine ⟨M,C,hC,fun n p q hp hq => ?_⟩
  let z := matchResult p q
  obtain ⟨feas,_,opt⟩ := separated_matching hp.2.1 hq.2.1
  refine ⟨z.1,⟨contacts p q z.1,feas,opt.2⟩,?_⟩
  simpa [layout,frame,start,blank,order,tape,result,centre,indices,z] using h ⟨n,p,q⟩

end
end Lumii.Driver.Consensus
