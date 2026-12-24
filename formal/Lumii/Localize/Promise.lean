import Lumii.Localize.Diagonal
import Lumii.Driver.MatchTransfer
import Lumii.Driver.Registration

/-! The promise bounds coverable triples among all n² labelled shifts.
Neither correctness nor a resource bound is required outside the promise.
The callers do not test it: the vote encoding always satisfies it. -/

open Lumii.Driver Lumii.Driver.Consensus Lumii.SphereChart
open Lumii.PlaneCut.Ram Lumii.PlaneCut.Ram.Scan Lumii.PlaneCut.Ram.Rewrite

namespace Lumii.Localize

def PromisedCount (P : Machine) (T S : ℕ → ℕ) : Prop :=
  ∀ (n : ℕ) (p q : Fin n → Space), StrictCloud p → StrictCloud q →
    count (shifts p q) ≤ Nat.choose n 3 →
    ∃ k, MatchingOpt p q k ∧
      RunsOn P (start () (fun i => (p i,q i))) ⟨[(k:ℝ)],[],[],[]⟩ (T n) (S n)

def PromisedLocation (P : Machine) (T S : ℕ → ℕ) : Prop :=
  ∀ (n : ℕ) (p q : Fin n → Space), StrictCloud p → StrictCloud q →
    count (shifts p q) ≤ Nat.choose n 3 →
    ∃ t : Space, (∃ J, MatchingAt p q t J ∧ ∀ y K, MatchingAt p q y K → K.card ≤ J.card) ∧
      RunsOn P (start () (fun i => (p i,q i))) ⟨words t,[],[],[]⟩ (T n) (S n)

-- The witness identifies the returned number; the caller need not compute it.
private theorem attaining {n : ℕ} (v : Fin n → Space) :
    ∃ x, ∀ y, (covered v y).length ≤ (covered v x).length := by
  let V := Set.range (fun x => (covered v x).length)
  have hb : BddAbove V := by
    refine ⟨n, ?_⟩
    rintro _ ⟨x,rfl⟩
    exact (List.length_filter_le _ _).trans_eq List.length_finRange
  obtain ⟨x,hx⟩ := Nat.sSup_mem (show V.Nonempty from ⟨_,0,rfl⟩) hb
  exact ⟨x, fun y => (le_csSup hb (Set.mem_range_self y)).trans_eq hx.symm⟩

theorem promised_count_adapter :
    ∃ (E : Machine) (C : ℕ), 0 < C ∧
      ∀ (P : Machine) (T S : ℕ → ℕ), PromisedCount P T S →
        CountSolver 3 (close ((call E).seq (call P)))
          (fun n => T n + C * (n + 1)) (fun n => S n + C * (n + 1)) := by
  obtain ⟨E,c,_,hE⟩ := match_encoder
  refine ⟨E,c+62,by omega,fun P T S hp n v _ hr => ?_⟩
  obtain ⟨hs,ht⟩ := strict_clouds v hr
  obtain ⟨k,hk,run⟩ := hp n (source v) (target v) hs ht (encoded_budget v)
  obtain ⟨x,opt⟩ := attaining v
  have h : MatchingOpt (source v) (target v) (covered v x).length :=
    (unpaired_votes v x opt (Equiv.refl _) (Equiv.refl _)).2.2
  rw [hk.unique h] at run
  have enc := (hE n v).relocate []
  have mid := run.relocate []
  simp only [List.append_nil,List.length_nil,Nat.add_zero] at enc mid
  refine ⟨x,opt,close_run ((enc.join mid).mono ?_ ?_)⟩ <;>
    simp only [Nat.add_mul,max_le_iff] <;> omega

theorem promised_location_adapter :
    ∃ (E A : Part) (C : ℕ), 0 < C ∧
      ∀ (P : Machine) (T S : ℕ → ℕ), PromisedLocation P T S →
        LocationSolver 3 (close ((E.seq (call P)).seq A))
          (fun n => T n + C * (n + 1)) (fun n => S n + C * (n + 1)) := by
  let X := Σ n : ℕ, (Fin n → Space) × Space
  obtain ⟨E,R,c,hc,hlink⟩ := vote_link
  obtain ⟨A,d,hA⟩ := repair_flow (n := fun z : X => z.1) (fun z => z.2.1) (fun z => z.2.2)
  refine ⟨E,R.seq A,c+d,by omega,fun P T S hp n v _ hr => ?_⟩
  obtain ⟨hs,ht⟩ := strict_clouds v hr
  obtain ⟨t,⟨J,hJ,best⟩,run⟩ := hp n (source v) (target v) hs ht (encoded_budget v)
  have post : A.Runs (start t v) ⟨words (repair v t),[],[],[]⟩ (d*(n+1)) (d*(n+1)) := by
    simpa only [layout,frame,start,order,tape,List.length_map,List.length_finRange,
      List.append_nil,List.length_nil,Nat.add_zero,pow_one] using hA ⟨n,v,t⟩ []
  have r := (hlink n v t P (T n) (S n) run).join post
  rw [seq_assoc] at r
  refine ⟨repair v t,repair_optimal v t hJ best,close_run (r.mono ?_ ?_)⟩ <;>
    simp only [Nat.add_mul] <;> omega

private theorem double_cost (T : ℕ → ℕ) (k c s : ℕ) :
    T (s * 2) + k * (s * 2 + 1) + c * (s + 1) ≤ T (2 * s) + (2 * k + c) * (s + 1) := by
  have h := Nat.mul_le_mul_left k (show s * 2 + 1 ≤ 2 * (s + 1) by omega)
  rw [← Nat.mul_assoc,Nat.mul_comm k 2] at h
  rw [Nat.mul_comm 2 s,Nat.add_mul]
  omega

theorem promised_decision :
    ∃ (E : Machine) (F A : Part) (C : ℕ), 0 < C ∧
      ∀ (P : Machine) (T S : ℕ → ℕ), PromisedCount P T S →
        DegeneracySolver 3 (close ((F.seq (call (close ((call E).seq (call P))))).seq A))
          (fun s => T (2 * s) + C * (s + 1)) (fun s => S (2 * s) + C * (s + 1)) := by
  obtain ⟨E,k,_,hadapt⟩ := promised_count_adapter
  obtain ⟨F,A,c,hc,hlink⟩ := decision_link (by decide : 2 ≤ 3)
  refine ⟨E,F,A,2*k+c,by omega,fun P T S hp s p hin => ?_⟩
  obtain ⟨b,hb,run⟩ := hlink _ _ _ (hadapt P T S hp) s p hin
  exact ⟨b,hb,run.mono (double_cost T k c s) (double_cost S k c s)⟩

theorem promised_hyperplane :
    ∃ (E A F B : Part) (C : ℕ), 0 < C ∧
      ∀ (P : Machine) (T S : ℕ → ℕ), PromisedLocation P T S →
        HyperplaneSolver 3 (close ((F.seq (call (close ((E.seq (call P)).seq A)))).seq B))
          (fun s => T (2 * s) + C * (s + 1)) (fun s => S (2 * s) + C * (s + 1)) := by
  obtain ⟨E,A,k,_,hadapt⟩ := promised_location_adapter
  obtain ⟨F,B,c,hc,hlink⟩ := location_transfer (by decide : 2 ≤ 3)
  refine ⟨E,A,F,B,2*k+c,by omega,fun P T S hp s p hin => ?_⟩
  obtain ⟨u,b,hu,hinc,hdec,run⟩ := hlink _ _ _ (hadapt P T S hp) s p hin
  exact ⟨u,b,hu,hinc,hdec,run.mono (double_cost T k c s) (double_cost S k c s)⟩

theorem promised_count_exponent
    (hard : ¬ ∃ (M : Machine) (T S : ℕ → ℕ), DegeneracySolver 3 M T S ∧ Faster 3 T) :
    ¬ ∃ (P : Machine) (T S : ℕ → ℕ), PromisedCount P T S ∧ Faster 3 T := by
  rintro ⟨P,T,S,hp,ht⟩
  obtain ⟨E,F,A,C,_,hlink⟩ := promised_decision
  refine hard ⟨_,_,_,hlink P T S hp,?_⟩
  simpa only [Nat.mul_two,Nat.two_mul] using Faster.transfer (by decide : 2 ≤ 3) ht C

theorem promised_location_exponent
    (hard : ¬ ∃ (M : Machine) (T S : ℕ → ℕ), DegeneracySolver 3 M T S ∧ Faster 3 T) :
    ¬ ∃ (P : Machine) (T S : ℕ → ℕ), PromisedLocation P T S ∧ Faster 3 T := by
  rintro ⟨P,T,S,hp,ht⟩
  obtain ⟨E,A,F,B,C,_,hlink⟩ := promised_hyperplane
  obtain ⟨Q,d,_,hQ⟩ := plane_decision 3
  refine hard ⟨_,_,_,hQ _ _ _ (hlink P T S hp),?_⟩
  simpa only [Nat.mul_two,Nat.two_mul,Nat.add_mul,Nat.add_assoc] using
    Faster.transfer (by decide : 2 ≤ 3) ht (C+d)

private theorem double_log {T : ℕ → ℕ} (ht : LogSaving 3 T) (C : ℕ) :
    LogSaving 3 (fun s => T (2 * s) + C * (s + 1)) := by
  simpa only [Nat.mul_two,Nat.two_mul] using LogSaving.transfer (by decide : 2 ≤ 3) ht C

theorem promised_count_log {P : Machine} {T S : ℕ → ℕ}
    (hp : PromisedCount P T S) (ht : LogSaving 3 T) :
    ∃ (M : Machine) (C : ℕ), 0 < C ∧ LogSaving 3 (fun s => T (2 * s) + C * (s + 1)) ∧
      DegeneracySolver 3 M (fun s => T (2 * s) + C * (s + 1))
        (fun s => S (2 * s) + C * (s + 1)) := by
  obtain ⟨E,F,A,C,hC,hlink⟩ := promised_decision
  exact ⟨_,C,hC,double_log ht C,hlink P T S hp⟩

theorem promised_location_log {P : Machine} {T S : ℕ → ℕ}
    (hp : PromisedLocation P T S) (ht : LogSaving 3 T) :
    ∃ (M : Machine) (C : ℕ), 0 < C ∧ LogSaving 3 (fun s => T (2 * s) + C * (s + 1)) ∧
      HyperplaneSolver 3 M (fun s => T (2 * s) + C * (s + 1))
        (fun s => S (2 * s) + C * (s + 1)) := by
  obtain ⟨E,A,F,B,C,hC,hlink⟩ := promised_hyperplane
  exact ⟨_,C,hC,double_log ht C,hlink P T S hp⟩

end Lumii.Localize
