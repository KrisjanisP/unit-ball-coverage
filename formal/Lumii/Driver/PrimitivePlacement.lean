import Lumii.Driver.PrimitiveRun
import Lumii.Driver.PrimitiveControl
import Lumii.Driver.SignedSchedule
import Lumii.Driver.NormalizeMatching

/-!
Compiling the placement and matching programs preserves their outputs and
space bounds. A path through an emitted block costs at most 23 ticks, while
counting both arms of every branch gives at most 29 control nodes.
-/

open Lumii.PlaneCut.Ram Lumii.PlaneCut.Ram.Scan Lumii.Reduction Lumii.ScoreBound

namespace Lumii.Driver.Addressed.Primitive
noncomputable section

theorem emit_nodes (pc : ℕ) (op : Ins) : (emit pc op).nodes.length ≤ 29 := by
  cases op
  case' scalar i => cases i
  all_goals
    simp only [emit,need,fetch,finishOp,result,pushWord,readWord,Block.nodes,
      List.length_cons,List.length_append,List.length_nil]
    decide

theorem compile_controls (M : Machine) :
    (controls (compile M)).length ≤ 1 + 29 * M.rom.length := by
  have bound (p : Program) (hp : ∀ c ∈ p, c.nodes.length ≤ 29) :
      (p.flatMap Block.nodes).length ≤ 29 * p.length := by
    induction p with
    | nil => simp
    | cons c p ih =>
      rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.mul_succ,Nat.add_comm]
      exact Nat.add_le_add (ih fun d hd => hp d (List.mem_cons_of_mem _ hd))
        (hp c List.mem_cons_self)
  rw [controls,List.length_cons,List.length_map,Nat.add_comm _ 1,← compile_length M]
  apply Nat.add_le_add_left
  apply bound
  intro c hc
  obtain ⟨i,hi,rfl⟩ := List.mem_mapIdx.mp hc
  exact emit_nodes i M.rom[i]

theorem unit_ball (D : ℕ) (hD : 2 ≤ D) :
    ∃ (p : Program) (C : ℕ), 0 < C ∧
      ∀ (n : ℕ) (a : Fin n → Vec D), ∃ x : Vec D,
        (∀ y, (covered a y).length ≤ (covered a x).length) ∧
          Runs p (start () a) (finish x ((covered a x).length:ℝ) (covered a x))
            (23 * (C * (n+1)^D)) (C * (n+1)) := by
  obtain ⟨M,C,hC,h⟩ := unit_ball_machine D hD
  refine ⟨compile M,C,hC,fun n a => ?_⟩
  obtain ⟨x,hx,hr⟩ := h n a
  exact ⟨x,hx,compiled hr⟩

/-- The compiled program returns the script-selected point even on ties. -/
theorem signed_ball (D : ℕ) (hD : 2 ≤ D) :
    ∃ (p : Program) (C : ℕ), 0 < C ∧
      ∀ (n : ℕ) (a : Fin n → Vec D) (r : Fin n → ℝ) (s : Fin n → Bool),
        (∀ i, 0 ≤ r i) →
        ∃ (Q : WeightScript.Code (Vec D) (Fin n)) (F : Finset (Score (Fin n))),
          F.card ≤ Q.cost ∧ Q.cost ≤ C * (n + 1) ^ D ∧
          (∀ f ∈ F, ∃ g : (Fin n → ℝ) →ₗ[ℝ] ℝ, f = ⇑g) ∧
          ∀ (w : Fin n → ℝ), (∀ i, 0 ≤ w i) →
            let z := Q.run w 0 (0, -1)
            z.2 = balls a r s w z.1 ∧
            (∀ y, balls a r s w y ≤ z.2) ∧
            Runs p (start () (fun i => (a i, r i, s i, w i)))
              (finish z.1 z.2 ((List.finRange n).filter (hits a r s z.1)))
              (23 * (C * (n + 1) ^ D)) (C * (n + 1)) ∧
            (∀ f ∈ F, f w ≤ z.2) ∧ (∃ f ∈ F, f w = z.2) := by
  obtain ⟨M,C,hC,h⟩ := linear_signed_ball_machine D hD
  refine ⟨compile M,C,hC,fun n a r s hr => ?_⟩
  obtain ⟨Q,F,hF,hQ,hl,hsol⟩ := h n a r s hr
  refine ⟨Q,F,hF,hQ,hl,fun w hw => ?_⟩
  obtain ⟨he,hopt,hrun,hs⟩ := hsol w hw
  exact ⟨he,hopt,compiled hrun,hs⟩

open Lumii.SphereChart Consensus

theorem translation :
    ∃ (p : Program) (C : ℕ), 0 < C ∧
      ∀ (n : ℕ) (R : Matrix3) (a b : Fin n → Space) (r w : Fin n → ℝ),
        (∀ i, 0 ≤ r i) → (∀ i, 0 ≤ w i) →
        ∃ t : Space, (∀ y, score R a b r w y ≤ score R a b r w t) ∧
          Runs p (start R (fun i => (a i,b i,r i,w i)))
            (finish t (score R a b r w t) (inliers R a b r t))
            (23 * (C * (n+1)^3)) (C * (n+1)) := by
  obtain ⟨M,C,hC,h⟩ := translation_machine
  refine ⟨compile M,C,hC,fun n R a b r w hr hw => ?_⟩
  obtain ⟨t,ht,hrun⟩ := h n R a b r w hr hw
  exact ⟨t,ht,compiled hrun⟩

theorem raw_matching :
    ∃ (p : Program) (C : ℕ), 0 < C ∧
      ∀ (n : ℕ) (R : Matrix3) (τ : ℝ) (a b : Fin n → Space),
        Isometry (Consensus.act R) → 0 < τ →
        (∀ i j, i ≠ j → 2 * τ < dist (a i) (a j)) →
        (∀ i j, i ≠ j → 2 * τ < dist (b i) (b j)) →
        ∃ (t : Space) (J : Finset (Fin n × Fin n)) (f : Fin n → ℝ),
          RawMatchingAt R τ a b t J ∧ (∀ y K, RawMatchingAt R τ a b y K → K.card ≤ J.card) ∧
          (∀ i, (f i = 0 ↔ ∀ j, (i,j) ∉ J) ∧ ∀ j, f i = (j.val:ℝ) + 1 ↔ (i,j) ∈ J) ∧
          Runs p (start (R,τ) (fun i => (a i,b i)))
            ⟨words (t,(J.card:ℝ)),(List.finRange n).map f,[],[]⟩
            (23 * (C * (n + 1)^4)) (C * (n + 1)) := by
  obtain ⟨M,C,hC,h⟩ := raw_unpaired_machine
  refine ⟨compile M,C,hC,fun n R τ a b hR hτ ha hb => ?_⟩
  obtain ⟨t,J,f,feas,opt,codes,hrun⟩ := h n R τ a b hR hτ ha hb
  exact ⟨t,J,f,feas,opt,codes,compiled hrun⟩

end
end Lumii.Driver.Addressed.Primitive
