import Lumii.Driver.LocationWitness
import Lumii.Driver.Repair
import Lumii.Driver.PlaneDecision

/-! One call to either translation-only interface. The original votes
are restored before deciding whether a crossed tie needs repair. Both
caller blocks are fixed before the solver and its resource functions. -/

open Lumii.PlaneCut.Ram Lumii.PlaneCut.Ram.Scan Lumii.SphereChart

namespace Lumii.Driver.Consensus
noncomputable section

theorem vote_link : ∃ (E A : Part) (C : ℕ), 0 < C ∧
    ∀ (n : ℕ) (v : Fin n → Space) (x : Space) (P : Machine) (t s : ℕ),
      RunsOn P (start () (fun i => (source v i, target v i))) ⟨words x,[],[],[]⟩ t s →
      ((E.seq (call P)).seq A).Runs (start () v) (start x v)
        (t+C*(n+1)) (s+C*(n+1)) := by
  obtain ⟨M,C,_,hM⟩ := match_encoder
  exact protect_rows M C (fun _ v => v)
    (fun _ v => start () (fun i => (source v i, target v i))) hM

theorem encoded_location {P : Machine} {T S : ℕ → ℕ} (h : RegistrationLocation P T S)
    {n : ℕ} (v : Fin n → Space) (hr : ∀ i j, ∃ t : ℚ, v i j = (t:ℝ)) :
    ∃ t, (∀ y, (covered v y).length ≤ (covered v (repair v t)).length) ∧
      RunsOn P (start () (fun i => (source v i, target v i)))
        ⟨words t,[],[],[]⟩ (T n) (S n) := by
  obtain ⟨hp,hq⟩ := strict_clouds v hr
  rcases h with prescribed | free
  · obtain ⟨t,opt,run⟩ := prescribed n (source v) (target v) hp hq
    refine ⟨t, fun y => le_trans ?_ (repair_dominates v t), run⟩
    simpa only [realize_votes] using opt y
  · obtain ⟨t,⟨J,hJ,best⟩,run⟩ := free n (source v) (target v) hp hq
    exact ⟨t,repair_optimal v t hJ best,run⟩

/-- Repeated votes are allowed. The caller needs neither a uniqueness
promise nor a rule for breaking ties. -/
theorem vote_location :
    ∃ (E A : Part) (C : ℕ), 0 < C ∧
      ∀ (P : Machine) (T S : ℕ → ℕ), RegistrationLocation P T S →
        ∀ (n : ℕ) (v : Fin n → Space), (∀ i j, ∃ t : ℚ, v i j = (t:ℝ)) →
          ∃ x, (∀ y, (covered v y).length ≤ (covered v x).length) ∧
            RunsOn (close ((E.seq (call P)).seq A)) (start () v)
              ⟨words x,[],[],[]⟩ (T n+C*(n+1)) (S n+C*(n+1)) := by
  let X := Σ n : ℕ, (Fin n → Space) × Space
  obtain ⟨E,R,c,hc,hlink⟩ := vote_link
  obtain ⟨A,d,hA⟩ := repair_flow (n := fun z : X => z.1) (fun z => z.2.1) (fun z => z.2.2)
  refine ⟨E,R.seq A,c+d,by omega,fun P T S hp n v hr => ?_⟩
  obtain ⟨t,opt,run⟩ := encoded_location hp v hr
  have post : A.Runs (start t v) ⟨words (repair v t),[],[],[]⟩ (d*(n+1)) (d*(n+1)) := by
    simpa only [layout,frame,start,order,tape,List.length_map,List.length_finRange,
      List.append_nil,List.length_nil,Nat.add_zero,pow_one] using hA ⟨n,v,t⟩ []
  have r := (hlink n v t P (T n) (S n) run).join post
  rw [seq_assoc] at r
  exact ⟨_,opt,close_run (r.mono (by rw [Nat.add_mul]; omega) (by rw [Nat.add_mul]; omega))⟩

theorem match_location_adapter :
    ∃ (E A : Part) (C : ℕ), 0 < C ∧
      ∀ (P : Machine) (T S : ℕ → ℕ), RegistrationLocation P T S →
        LocationSolver 3 (close ((E.seq (call P)).seq A))
          (fun n => T n+C*(n+1)) (fun n => S n+C*(n+1)) := by
  obtain ⟨E,A,C,hC,h⟩ := vote_location
  exact ⟨E,A,C,hC,fun P T S hp n v _ hr => h P T S hp n v hr⟩

/-- Two points in each cloud per integer source point. The output
contains an equation and all incident original labels, in order. -/
theorem match_hyperplane :
    ∃ (E A F B : Part) (C : ℕ), 0 < C ∧
      ∀ (P : Machine) (T S : ℕ → ℕ), RegistrationLocation P T S →
        HyperplaneSolver 3 (close ((F.seq (call (close ((E.seq (call P)).seq A)))).seq B))
          (fun n => T (n*2)+C*(n+1)) (fun n => S (n*2)+C*(n+1)) := by
  obtain ⟨E,A,k,_,hadapt⟩ := match_location_adapter
  obtain ⟨F,B,c,hc,hlink⟩ := location_transfer (by decide : 2 ≤ 3)
  refine ⟨E,A,F,B,2*k+c,by omega,fun P T S hp n p hin => ?_⟩
  obtain ⟨u,b,hu,hinc,hdec,run⟩ := hlink _ _ _ (hadapt P T S hp) n p hin
  have hcost := Nat.mul_le_mul_left k (show n*2+1 ≤ 2*(n+1) by omega)
  rw [← Nat.mul_assoc,Nat.mul_comm k 2] at hcost
  refine ⟨u,b,hu,hinc,hdec,run.mono ?_ ?_⟩ <;> simp only [Nat.add_mul] <;> omega

theorem match_location_log {P : Machine} {T S : ℕ → ℕ}
    (hp : RegistrationLocation P T S) (ht : LogSaving 3 T) :
    ∃ (M : Machine) (C : ℕ), 0 < C ∧ LogSaving 3 (fun n => T (n*2)+C*(n+1)) ∧
      HyperplaneSolver 3 M (fun n => T (n*2)+C*(n+1)) (fun n => S (n*2)+C*(n+1)) := by
  obtain ⟨E,A,F,B,C,hC,hlink⟩ := match_hyperplane
  exact ⟨_,C,hC,ht.transfer (by decide) C,hlink P T S hp⟩

theorem match_location_exponent
    (hard : ¬ ∃ (M : Machine) (T S : ℕ → ℕ), DegeneracySolver 3 M T S ∧ Faster 3 T) :
    ¬ ∃ (P : Machine) (T S : ℕ → ℕ), RegistrationLocation P T S ∧ Faster 3 T := by
  rintro ⟨P,T,S,hp,ht⟩
  obtain ⟨E,A,F,B,C,_,hlink⟩ := match_hyperplane
  obtain ⟨Q,d,_,hQ⟩ := plane_decision 3
  have hg := hQ _ _ _ (hlink P T S hp)
  refine hard ⟨_,_,_,hg,?_⟩
  simpa only [Nat.add_mul,Nat.add_assoc] using Faster.transfer (by decide : 2 ≤ 3) ht (C+d)

end
end Lumii.Driver.Consensus
