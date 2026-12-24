import Lumii.Driver.FlatRun

/-! The flat ROM for a single successful scalar comparison takes all 23 ticks. -/

namespace MaxCover.FlatTiming
open Lumii.Driver.Addressed Lumii.Driver.Addressed.Primitive
open Lumii.PlaneCut.Ram.Scan

noncomputable section

/-- Count only the chosen arm, including the jump out of the block. -/
private def pathLength (c : Block) (x : File) : ℕ :=
  match c with
  | .jump _ => 1
  | .exec op tail => pathLength tail (op.act x) + 1
  | .branch t yes no => (if t.run x then pathLength yes x else pathLength no x) + 1

variable {b : ℕ}

private def Timed (p : Program) (x y : Config b) (n : ℕ) : Prop :=
  (tick p)^[n] x = y ∧ ∀ i < n, Safe ((tick p)^[i] x) ∧ ((tick p)^[i] x).pc ≠ none

private theorem timed_step {p : Program} {c : Block} {x : Store b} {y z : Config b} {n : ℕ}
    (hs : Safe ⟨some c,x⟩) (ht : tick p ⟨some c,x⟩ = y) (h : Timed p y z n) :
    Timed p ⟨some c,x⟩ z (n+1) := by
  constructor
  · rw [Function.iterate_succ_apply,ht,h.1]
  · rintro (_|i) hi
    · exact ⟨hs,by simp⟩
    · rw [Function.iterate_succ_apply,ht]
      exact h.2 i (Nat.lt_of_succ_lt_succ hi)

private theorem timed_block (p : Program) (c : Block) (x : File) (h : c.Safe b x) :
    Timed p ⟨some c,cut b x⟩ (entry p (c.eval x).1 (cut b (c.eval x).2)) (pathLength c x) := by
  induction c generalizing x with
  | jump i =>
    refine ⟨rfl,fun j hj => ?_⟩
    change j < 1 at hj
    rw [show j = 0 by omega]
    exact ⟨⟨h,trivial⟩,by simp⟩
  | exec op tail ih =>
    have hv := Atom.valid_cut h.2.1
    refine timed_step ⟨h.1,hv⟩ ?_ (ih (op.act x) h.2.2)
    simp only [tick,dite_eq_left hv,Atom.perform_cut h.2.1]
  | branch t yes no hy hn =>
    have hs : Safe ⟨some (.branch t yes no),cut b x⟩ := ⟨h.fits,trivial⟩
    cases ht : t.run x <;> simp [Block.Safe,Block.eval,pathLength,ht] at h ⊢
    · refine timed_step hs ?_ (hn x h)
      simp [tick,Test.check_cut,ht]
    · refine timed_step hs ?_ (hy x h)
      simp [tick,Test.check_cut,ht]

private theorem project_live {p : Program} {x : Config b} (hm : x.pc ∈ controls p)
    (hl : x.pc ≠ none) : (Flat.project p x).pc ≠ (Flat.flatten p).stop := by
  intro he
  have h := (Flat.stop_iff p _).mpr he
  rw [Flat.code_project hm] at h
  cases hc : x.pc with
  | none => exact hl hc
  | some c => cases c <;> simp [hc,Flat.encode] at h

private theorem timed_trace {p : Program} {x y : Store b} {n : ℕ}
    (h : Timed p (entry p 0 x) ⟨none,y⟩ n) (hy : ∀ a, y.top a ≤ b) :
    let r := Flat.flatten p
    ∃ f, Flat.Trace r x f ∧ (∀ i, Flat.Safe r (f i)) ∧ (∀ i < n, (f i).pc ≠ r.stop) ∧
      f n = ⟨r.stop,y⟩ ∧ ∀ i ≥ n, f i = f n := by
  let a := entry p 0 x
  have fixed : tick p ((tick p)^[n] a) = (tick p)^[n] a := by
    unfold a
    rw [h.1]
    rfl
  have stable (i : ℕ) (hi : n ≤ i) : (tick p)^[i] a = (tick p)^[n] a := by
    rw [show i = i-n+n by omega,Function.iterate_add_apply]
    exact Function.iterate_fixed fixed _
  have safe (i : ℕ) : Safe ((tick p)^[i] a) := by
    rcases lt_or_ge i n with hi | hi
    · exact (h.2 i hi).1
    · rw [stable i hi]
      unfold a
      rw [h.1]
      exact ⟨hy,trivial⟩
  let f := fun i : ℕ => Flat.project p ((tick p)^[i] a)
  have hr (i : ℕ) := Flat.project_reachable p 0 x i (safe i)
  refine ⟨f,⟨Flat.project_entry p x,?_⟩,fun i => (hr i).1,
    fun i hi => project_live (reachable_control p 0 x i) (h.2 i hi).2,
    congrArg (Flat.project p) h.1,fun i hi => congrArg (Flat.project p) (stable i hi)⟩
  intro i
  unfold f
  rw [Function.iterate_succ_apply']
  exact (hr i).2

/-- Operand stack `[5,5,7,11]` from bottom to top, with all tapes empty. -/
def tieStart : State :=
  ⟨0,fun _ => 0,⟨(fun | none => 4 | some _ => 0),
    (fun | 0 => 5 | 4 => 5 | 8 => 7 | 12 => 11 | _ => 97)⟩⟩

private theorem tie_length (tmp : Fin 4 → ℝ) (addr : ℕ) :
    pathLength (emit 0 (.scalar .le)) (input tieStart tmp addr) = 23 := by
  have finish (x : File) : pathLength (finishOp 0 (.scalar .le)) x = 6 := by
    rw [finishOp,pathLength]
    split <;> rfl
  change pathLength (readWord none 0 (readWord none 1 (readWord none 2 (readWord none 3
    (finishOp 0 (.scalar .le)))))) (input tieStart tmp addr) + 1 = 23
  simp only [readWord,pathLength,finish]

/-- The first stop occurs at tick 23, with the tie resolved in favor of 7.
The entire flat state, including scratch registers, stays fixed thereafter. -/
theorem scalar_le_tie_exact (tmp : Fin 4 → ℝ) (addr : ℕ) :
    let r := Flat.flatten [emit 0 (.scalar .le)]
    ∃ f, Flat.Trace r (cut 4 (input tieStart tmp addr)) f ∧
      (∀ i, Flat.Safe r (f i)) ∧ (∀ i < 23, (f i).pc ≠ r.stop) ∧
      (f 23).pc = r.stop ∧ (f 23).file.mem 0 = 7 ∧ (f 23).file.top none = 1 ∧
      ∀ i ≥ 23, f i = f 23 := by
  have hx : tieStart.Fits 4 := by intro a; fin_cases a <;> decide
  have hy : (act (.scalar .le) tieStart).next.Fits 4 := by intro a; fin_cases a <;> decide
  obtain ⟨hs,t,d,he⟩ := emit_correct (.scalar .le) tieStart tmp addr hx hy
  rw [show tieStart.pc = 0 from rfl] at he
  have h := timed_block [emit 0 (.scalar .le)] (emit 0 (.scalar .le)) _ hs
  rw [he,tie_length] at h
  obtain ⟨f,ht,ha,hl,hf,hst⟩ := timed_trace (p := [emit 0 (.scalar .le)])
    (x := cut 4 (input tieStart tmp addr)) (y := cut 4 (input (act (.scalar .le) tieStart).next t d))
    (n := 23) h hy
  refine ⟨f,ht,ha,hl,?_,?_,?_,hst⟩ <;> rw [hf] <;> try rfl
  change (if (5 : ℝ) ≤ 5 then 7 else 11) = (7 : ℝ)
  norm_num

end
end MaxCover.FlatTiming
