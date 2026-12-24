import Lumii.Driver.OracleRecursion

/-!
Preserve the exact oracle size in the all-dimensional running-time
bound. The final scan reports the original labels, including ties,
repeated constraints and zero weights.
-/

open Lumii.Reduction Lumii.PlaneCut.Ram.Scan

namespace Lumii.Driver
noncomputable section

def BudgetSolver (D : ℕ) (T S : ℕ → ℕ) : Prop :=
  ∃ (M : Machine) (C : ℕ), 0 < C ∧
    ∀ (n : ℕ) (p : Fin n → Vec D) (r : Fin n → ℝ) (s : Fin n → Bool) (w : Fin n → ℝ),
      (∀ i, 0 ≤ r i) → (∀ i, 0 ≤ w i) →
      ∃ x : Vec D, (∀ y, balls p r s w y ≤ balls p r s w x) ∧
        RunsOn M (start () (fun i => (p i,r i,s i,w i)))
          (finish x (balls p r s w x) ((List.finRange n).filter (hits p r s x)))
          (C * T n) (S n + C * (n+1))

private structure Legal (D : ℕ) where
  n : ℕ
  p : Fin n → Vec D
  r : Fin n → ℝ
  s : Fin n → Bool
  w : Fin n → ℝ
  hr : ∀ i, 0 ≤ r i
  hw : ∀ i, 0 ≤ w i

theorem cap_solver_transfer (D : ℕ) (hD : 2 ≤ D) {P : Machine} {T S : ℕ → ℕ}
    (hP : CapOracle P T S) : BudgetSolver D (sectionTime T (D-2)) S := by
  obtain ⟨d,rfl⟩ : ∃ d, D = d+2 := ⟨D-2,by omega⟩
  rw [Nat.add_sub_cancel]
  let X := Legal (d+2)
  let n (x : X) := x.n
  let B := ballRows (fun x : X => x.p) (fun x => x.r) (fun x => x.s) (fun x => x.w)
  let V := tape (order n) B
  obtain ⟨z,hz,main⟩ := placementWith (n := n) hP d
    (fun x => x.p) (fun x => x.r) (fun x => x.s) (fun x => x.w) (fun x => x.hr) (fun x => x.hw)
  have body : Timed (sectionTime T d) S n (layout (blank X) V) (layout z V) :=
    Timed.congr main (by simp [len,n,order]) (fun _ _ => rfl) (fun _ _ => rfl)
  have last := report (n := n) (fun x => x.p) (fun x => x.r) (fun x => x.s) (fun x => x.w) z
  obtain ⟨block,C,run⟩ := body.seq (last.linear S (sectionTime_linear T d))
  refine ⟨close block,C+1,Nat.succ_pos _,fun m p r s w hr hw => ?_⟩
  let x : X := ⟨m,p,r,s,w,hr,hw⟩
  refine ⟨(z x).1,fun y => ((hz x).2 y).trans (hz x).1.le,?_⟩
  have he : layout (blank X) V x [] = start () (fun i => (p i,r i,s i,w i)) := by
    simp [layout,tape,order,frame,start,V,n,x,B,blank]
    rfl
  have ho : words (z x) ++ [] = List.ofFn (z x).1.ofLp ++ [(z x).2] := by
    rw [List.append_nil,← words_vec,← words_real,← words_prod]
  have h := close_run (run x [])
  simp only [he,ho,List.length_nil,Nat.add_zero] at h
  have hval : (z x).2 = balls p r s w (z x).1 := (hz x).1
  rw [← hval]
  exact h.mono (Nat.mul_le_mul_right _ (Nat.le_succ C))
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_succ C)) _)

theorem signed_transfer (D : ℕ) (hD : 2 ≤ D) {P : Machine} {T S : ℕ → ℕ}
    (hP : CircleOracle P T S) :
    BudgetSolver D (fun n => (T (n*2) + sortCost n) * (n+1)^(D-2)) (fun n => S (n*2)) := by
  obtain ⟨_,_,C,hC,hcap⟩ := cap_oracle
  obtain ⟨M,K,_,hM⟩ := cap_solver_transfer D hD (hcap P T S @hP)
  refine ⟨M,K*(C+1)+C,by omega,fun n p r s w hr hw => ?_⟩
  obtain ⟨x,hopt,hrun⟩ := hM n p r s w hr hw
  refine ⟨x,hopt,hrun.mono ?_ ?_⟩
  · dsimp only [sectionTime]
    have hs : n + 1 ≤ sortCost n := by
      rw [sortCost]
      exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    have h1 : T (n*2) + C * sortCost n + (n+1) ≤ (C+1) * (T (n*2) + sortCost n) := by
      rw [Nat.succ_mul,Nat.mul_add]
      omega
    have h2 := Nat.mul_le_mul_left K (Nat.mul_le_mul_right ((n+1)^(D-2)) h1)
    refine h2.trans ?_
    rw [Nat.mul_assoc (C+1),← Nat.mul_assoc K (C+1)]
    exact Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
  · dsimp only
    have hk : K * (n+1) ≤ K * (C+1) * (n+1) :=
      Nat.mul_le_mul_right (n+1) (Nat.le_mul_of_pos_right K (Nat.succ_pos C))
    rw [Nat.add_mul]
    omega

end
end Lumii.Driver
