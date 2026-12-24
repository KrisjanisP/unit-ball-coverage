import Lumii.Driver.MatchTape
import Lumii.Driver.Isolated
import Lumii.Driver.Speedups

/-! One encoding works whether or not correspondences are prescribed.
The same program serves both reductions, even on the stronger promise. -/

open Lumii.PlaneCut.Ram Lumii.PlaneCut.Ram.Scan Lumii.PlaneCut.Ram.Rewrite
open Lumii.SphereChart

namespace Lumii.Driver.Consensus
noncomputable section

def PrescribedCount (P : Machine) (T S : ℕ → ℕ) : Prop :=
  ∀ (n : ℕ) (p q : Fin n → Space), StrictCloud p → StrictCloud q →
    ∃ t : Space, (∀ y, (matched p q y).length ≤ (matched p q t).length) ∧
      RunsOn P (start () (fun i => (p i,q i)))
        ⟨[((matched p q t).length:ℝ)],[],[],[]⟩ (T n) (S n)

theorem MatchCount.restrict {P : Machine} {T S : ℕ → ℕ} (h : MatchCount P T S) :
    PrescribedCount P T S :=
  fun n p q hp hq => h n p q hp.1 hq.1

def RegistrationCount (P : Machine) (T S : ℕ → ℕ) : Prop :=
  PrescribedCount P T S ∨ UnpairedCount P T S

theorem encoded_count {P : Machine} {T S : ℕ → ℕ} (hp : RegistrationCount P T S)
    {n : ℕ} (v : Fin n → Space) (hr : ∀ i j, ∃ t : ℚ, v i j = (t:ℝ)) :
    ∃ x, (∀ y, (covered v y).length ≤ (covered v x).length) ∧
      RunsOn P (start () (fun i => (source v i, target v i)))
        ⟨[((covered v x).length:ℝ)],[],[],[]⟩ (T n) (S n) := by
  obtain ⟨hs,ht⟩ := strict_clouds v hr
  rcases hp with prescribed | free
  · obtain ⟨t,opt,run⟩ := prescribed n (source v) (target v) hs ht
    rw [realize_votes] at run
    exact ⟨t, fun y => by simpa only [realize_votes] using opt y, run⟩
  obtain ⟨k,hk,run⟩ := free n (source v) (target v) hs ht
  -- Existence of a maximizer is used only to identify the returned number.
  let V := Set.range (fun x => (covered v x).length)
  have hb : BddAbove V := by
    refine ⟨n, ?_⟩
    rintro _ ⟨x,rfl⟩
    exact (List.length_filter_le _ _).trans_eq List.length_finRange
  obtain ⟨x,hx⟩ := Nat.sSup_mem (show V.Nonempty from ⟨_,0,rfl⟩) hb
  have opt (y : Space) : (covered v y).length ≤ (covered v x).length :=
    (le_csSup hb (Set.mem_range_self y)).trans_eq hx.symm
  have h : MatchingOpt (source v) (target v) (covered v x).length :=
    (unpaired_votes v x opt (Equiv.refl _) (Equiv.refl _)).2.2
  rw [hk.unique h] at run
  exact ⟨x,opt,run⟩

theorem match_adapter :
    ∃ (E : Machine) (C : ℕ), 0 < C ∧
      ∀ (P : Machine) (T S : ℕ → ℕ), RegistrationCount P T S →
        CountSolver 3 (close ((call E).seq (call P)))
          (fun n => T n + C * (n + 1)) (fun n => S n + C * (n + 1)) := by
  obtain ⟨E, k, _, hE⟩ := match_encoder
  refine ⟨E, k + 62, by omega, fun P T S hp n v _ hr => ?_⟩
  obtain ⟨t, opt, run⟩ := encoded_count hp v hr
  refine ⟨t, opt, ?_⟩
  have enc := (hE n v).relocate []
  have mid := run.relocate []
  simp only [List.append_nil, List.length_nil, Nat.add_zero] at enc mid
  have hpad : 62 ≤ 62 * (n + 1) := by omega
  refine close_run ((enc.join mid).mono ?_ ?_) <;>
    simp only [Nat.add_mul, max_le_iff] <;> omega

theorem match_decision :
    ∃ (E : Machine) (F A : Part) (C : ℕ), 0 < C ∧
      ∀ (P : Machine) (T S : ℕ → ℕ), RegistrationCount P T S →
        DegeneracySolver 3 (close ((F.seq (call (close ((call E).seq (call P))))).seq A))
          (fun n => T (n * 2) + C * (n + 1)) (fun n => S (n * 2) + C * (n + 1)) := by
  obtain ⟨E, k, hk, hadapt⟩ := match_adapter
  obtain ⟨F, A, c, hc, hlink⟩ := decision_link (by decide : 2 ≤ 3)
  refine ⟨E, F, A, 2 * k + c, by omega, fun P T S hp n p hin => ?_⟩
  obtain ⟨b, hb, run⟩ := hlink _ _ _ (hadapt P T S hp) n p hin
  have hcost := Nat.mul_le_mul_left k (show n * 2 + 1 ≤ 2 * (n + 1) by omega)
  rw [← Nat.mul_assoc, Nat.mul_comm k 2] at hcost
  refine ⟨b, hb, run.mono ?_ ?_⟩ <;> simp only [Nat.add_mul] <;> omega

theorem match_exponent
    (hard : ¬ ∃ (M : Machine) (T S : ℕ → ℕ), DegeneracySolver 3 M T S ∧ Faster 3 T) :
    ¬ ∃ (P : Machine) (T S : ℕ → ℕ), RegistrationCount P T S ∧ Faster 3 T := by
  rintro ⟨P, T, S, hp, ht⟩
  obtain ⟨E, F, A, C, _, hlink⟩ := match_decision
  exact hard ⟨close ((F.seq (call (close ((call E).seq (call P))))).seq A),
    fun n => T (n * 2) + C * (n + 1), fun n => S (n * 2) + C * (n + 1),
    hlink P T S hp, Faster.transfer (by decide) ht C⟩

theorem match_log {P : Machine} {T S : ℕ → ℕ}
    (hp : RegistrationCount P T S) (ht : LogSaving 3 T) :
    ∃ (M : Machine) (C : ℕ), 0 < C ∧ LogSaving 3 (fun n => T (n * 2) + C * (n + 1)) ∧
      DegeneracySolver 3 M (fun n => T (n * 2) + C * (n + 1))
        (fun n => S (n * 2) + C * (n + 1)) := by
  obtain ⟨E, F, A, C, hC, hlink⟩ := match_decision
  exact ⟨close ((F.seq (call (close ((call E).seq (call P))))).seq A), C, hC,
    LogSaving.transfer (by decide) ht C, hlink P T S hp⟩

end
end Lumii.Driver.Consensus
