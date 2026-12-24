import Lumii.Driver.Location

/-! Project a full answer to its count. The two restricted placement
interfaces each have a fixed solver with the original asymptotic bounds. -/

open Lumii.PlaneCut.Ram Lumii.PlaneCut.Ram.Scan Lumii.PlaneCut.Ram.Rewrite
open Lumii.Reduction

namespace Lumii.Driver
noncomputable section

theorem keep_count (D : ℕ) :
    ∃ (A : Part) (C : ℕ), 0 < C ∧
      ∀ (P : Machine) {n : ℕ} (p : Fin n → Vec D) (x : Vec D) (t s : ℕ),
        RunsOn P (start () p) (finish x ((covered p x).length:ℝ) (covered p x)) t s →
        RunsOn (close ((call P).seq A)) (start () p) ⟨[((covered p x).length:ℝ)],[],[],[]⟩
          (t+C*(n+1)) (s+C*(n+1)) := by
  have i := Circuit.refl (fun u : Vec D × ℝ => (u,(),(),()))
  obtain ⟨q,hq⟩ := ports_run ((i.fst.snd.pair i.fst.snd).pair i.snd)
  refine ⟨q.seq (Part.pass dropLabel),q.size+(Part.pass dropLabel).size+D+32,by omega,?_⟩
  intro P n p x t s run
  let L := (covered p x).map (fun i => (i.val:ℝ))
  have first := run.relocate []
  have dup := hq (x,((covered p x).length:ℝ)) ⟨[],L,[],[]⟩
  have last := dropLabels_run L [((covered p x).length:ℝ)]
  simp only [finish,ports,Quad.join,words_prod,words_unit,words_real,words_vec,
    List.append_nil,List.nil_append,List.cons_append,L,List.length_map,List.length_nil]
    at first dup last
  have hl : (covered p x).length ≤ n := by
    unfold covered
    exact (List.length_filter_le _ _).trans_eq List.length_finRange
  have ht := Nat.mul_le_mul_left (Part.pass dropLabel).size hl
  apply close_run
  refine (first.join (dup.join last)).mono ?_ ?_ <;>
    simp only [Quad.size,List.length_append,List.length_ofFn,List.length_cons,
      List.length_nil,List.length_map,Nat.add_mul,Nat.mul_add,Nat.mul_one] <;> omega

theorem count_adapter (D : ℕ) :
    ∃ (A : Part) (C : ℕ), 0 < C ∧ ∀ (P : Machine) (T S : ℕ → ℕ),
      RationalSolver D P T S → CountSolver D (close ((call P).seq A))
        (fun n => T n+C*(n+1)) (fun n => S n+C*(n+1)) := by
  obtain ⟨A,C,hC,hA⟩ := keep_count D
  refine ⟨A,C,hC,fun P T S hp n p hin hrat => ?_⟩
  obtain ⟨x,opt,run⟩ := hp n p hin hrat
  exact ⟨x,opt,hA P p x (T n) (S n) run⟩

/-- Votes can repeat even if the two individual clouds have distinct sites. -/
theorem all_counts (D : ℕ) (hd : 2 ≤ D) :
    ∃ (P : Machine) (C : ℕ), 0 < C ∧ ∀ (n : ℕ) (p : Fin n → Vec D),
      ∃ x : Vec D, (∀ y, (covered p y).length ≤ (covered p x).length) ∧
        RunsOn P (start () p) ⟨[((covered p x).length:ℝ)],[],[],[]⟩ (C*(n+1)^D) (C*(n+1)) := by
  obtain ⟨M,C₁,_,hM⟩ := unit_ball_machine D hd
  obtain ⟨A,C₂,hC₂,hA⟩ := keep_count D
  refine ⟨close ((call M).seq A),C₁+C₂,by omega,fun n p => ?_⟩
  obtain ⟨x,opt,run⟩ := hM n p
  have hrun := hA M p x (C₁*(n+1)^D) (C₁*(n+1)) run
  have hpow : n + 1 ≤ (n + 1) ^ D := Nat.le_pow (by omega)
  have ht := Nat.mul_le_mul_left C₂ hpow
  refine ⟨x,opt,hrun.mono ?_ ?_⟩ <;> simp only [Nat.add_mul] <;> omega

theorem output_interfaces (D : ℕ) (hd : 2 ≤ D) :
    ∃ (P Q : Machine) (C : ℕ), 0 < C ∧
      CountSolver D P (fun n => C*(n+1)^D) (fun n => C*(n+1)) ∧
      LocationSolver D Q (fun n => C*(n+1)^D) (fun n => C*(n+1)) := by
  obtain ⟨M,C₁,hC₁,hM⟩ := unit_ball_machine D hd
  have hs : RationalSolver D M (fun n => C₁*(n+1)^D) (fun n => C₁*(n+1)) :=
    fun n p _ _ => hM n p
  obtain ⟨A₁,C₂,hC₂,hc⟩ := count_adapter D
  obtain ⟨A₂,C₃,hC₃,hl⟩ := location_adapter D
  refine ⟨close ((call M).seq A₁),close ((call M).seq A₂),C₁+C₂+C₃,by omega,?_,?_⟩
  · intro n p hin hrat
    obtain ⟨x,opt,run⟩ := hc M (fun n => C₁*(n+1)^D) (fun n => C₁*(n+1)) hs n p hin hrat
    have hpow : n + 1 ≤ (n + 1) ^ D := Nat.le_pow (by omega)
    have ht := Nat.mul_le_mul_left C₂ hpow
    refine ⟨x,opt,run.mono ?_ ?_⟩ <;> simp only [Nat.add_mul] <;> omega
  · intro n p hin hrat
    obtain ⟨x,opt,run⟩ := hl M (fun n => C₁*(n+1)^D) (fun n => C₁*(n+1)) hs n p hin hrat
    have hpow : n + 1 ≤ (n + 1) ^ D := Nat.le_pow (by omega)
    have ht := Nat.mul_le_mul_left C₃ hpow
    refine ⟨x,opt,run.mono ?_ ?_⟩ <;> simp only [Nat.add_mul] <;> omega

end
end Lumii.Driver
