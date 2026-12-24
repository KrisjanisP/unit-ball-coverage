import Lumii.Localize.FlowConsume
import Lumii.Localize.FlowUnique
import Lumii.Localize.Transient

/-!
The controller runs from one entry frame to the final report. The witness
is independent of the initial store. Sorting, tables and controller events
still have structural charges, separate from the primitive calls.
-/

open Lumii.SphereChart Lumii.Driver Lumii.Driver.Consensus
open Lumii.Driver.Addressed Lumii.Driver.Addressed.Primitive
open Flat.Exchange
namespace Lumii.Localize.Implicit.Addressed.Flow
noncomputable section
open scoped Classical

variable {n b : ℕ} {R : Flat.ROM} {p q : Fin n → Space} {u v : State n b}
  {y : Store b} {e t d e' t' d' s l s' l' : ℕ}

/-- Every prefix leaves a path to the same report with the exact remaining
charges and the original space and depth ceilings. -/
theorem Path.continuation (h : Path R p q u (.halt y) e t d s l)
    (h' : Path R p q u v e' t' d' s' l') :
    ∃ i j k, Path R p q v (.halt y) i j k s l ∧
      e' + i = e ∧ t' + j = t ∧ d' + k = d := by
  generalize hw : (State.halt y : State n b) = w at h
  induction h generalizing e' t' d' with
  | nil hs hl =>
    cases hw
    cases h' with
    | nil => exact ⟨0,0,0,.nil hs hl,rfl,rfl,rfl⟩
    | cons _ _ step => exact (no_step_halt step).elim
  | cons hs hl step tail ih =>
    cases h' with
    | nil =>
      cases hw
      exact ⟨_,_,_,.cons hs hl step tail,Nat.zero_add _,Nat.zero_add _,Nat.zero_add _⟩
    | cons _ _ step' tail' =>
      obtain ⟨rfl,rfl,rfl,rfl⟩ := step.unique step'
      obtain ⟨i,j,k,rest,he,ht,hd⟩ := ih tail' hw
      exact ⟨i,j,k,rest,by rw [Nat.add_assoc,he],by rw [Nat.add_assoc,ht],
        by rw [Nat.add_assoc,hd]⟩

theorem Path.progress (h : Path R p q u (.halt y) e t d s l)
    (h' : Path R p q u v e' t' d' s' l') :
    v = .halt y ∨ ∃ w i j k, Step R p q v w i j k ∧
      ∀ w' i' j' k', Step R p q v w' i' j' k' → w = w' ∧ i = i' ∧ j = j' ∧ k = k' := by
  obtain ⟨_,_,_,rest,_⟩ := h.continuation h'
  cases rest with
  | nil => exact Or.inl rfl
  | cons _ _ step => exact Or.inr ⟨_,_,_,_,step,fun _ _ _ _ => step.unique⟩

theorem streaming_search :
    ∃ (R : Flat.ROM) (A C : ℕ), 0 < A ∧ 0 < C ∧ ∀ {n : ℕ} (p q : Fin n → Space),
      Separated p → Separated q →
      ∃ B : Fin n → Space,
        (∀ i k, B i k ≤ q i k ∧ q i k ≤ B i k + 1) ∧
        (∀ i j k, B i k < B j k → B i k + 1 < B j k) ∧ Function.Injective B ∧
        (∀ k, (ordered (fun i => q i k) (List.finRange n)).map (fun i => (i,B i k)) =
          greedy (fun i => q i k) (List.finRange n)) ∧
        ∃ z : Winner 3,
        let M := contacts p q z.1
        MatchingAt p q z.1 M ∧ z.2 = (M.card:ℝ) ∧ MatchingOpt p q M.card ∧
        (∀ i, (partner p q z.1 i = 0 ↔ ∀ j, (i,j) ∉ M) ∧
          ∀ j, partner p q z.1 i = (j.val:ℝ) + 1 ↔ (i,j) ∈ M) ∧
        ∀ x : Store (A*(n+1)), ∃ y e t d s,
          let J := List.finRange 3
          let u := State.run [.enter J (tables B [] J) (initial n)] (0,-1) x
          Path R p q u (.halt y) e t d s 4 ∧
          Fits R p q u (.halt y) e t d s 4 (5*s + 8*(A*(n+1)) + 2) ∧
          readback y = reportOut p q z ∧ decodeWinner (readback y) = z ∧
          d ≤ 128*n^2 + 16*(n+1) ∧
          sorting n + work B [] J + e + t + d ≤ C * budget p q ∧
          n + 1 + slots (tables B [] J) + peak B [] J + (5*s + 8*(A*(n+1)) + 2) +
            4*(A*(n+1)) + 25 ≤ C*(n+1) := by
  obtain ⟨R,A,C,hA,hC,hs⟩ := sequential_search
  refine ⟨R,A,12*C,hA,by omega,fun {n} p q hp hq => ?_⟩
  obtain ⟨B,hc,hg,hi,ho,walk,hm,hz,hopt,hp',run⟩ := hs p q hp hq
  refine ⟨B,hc,hg,hi,ho,solve p q (online p B),hm,hz,hopt,hp',fun x => ?_⟩
  obtain ⟨y,t,d,chain,hy,hd,htraffic,htime,hspace⟩ := run x
  obtain ⟨e,path,he⟩ := walk_path walk chain
  rw [List.length_finRange] at path
  refine ⟨y,e,t,d,_,path,path.fits,hy,hd,htraffic,?_,?_⟩
  · have hbase : (n+1)^2 ≤ budget p q :=
      (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans (Nat.le_add_right _ _)
    have hpos : 0 < C * budget p q := Nat.mul_pos hC (lt_of_lt_of_le (by positivity) hbase)
    rw [Nat.mul_assoc 12 C]
    omega
  · rw [Nat.mul_assoc 12 C]
    omega

end
end Lumii.Localize.Implicit.Addressed.Flow
