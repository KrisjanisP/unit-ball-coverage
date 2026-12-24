import Lumii.Driver.Header
import Lumii.Driver.Call
import Lumii.Driver.CleanExit
import Lumii.Driver.Build.Flow

/-! Invoke the fixed planar solver while preserving suspended calls. -/

open Lumii.PlaneCut Lumii.PlaneCut.Ram Lumii.PlaneCut.Ram.Rewrite Lumii.SphereChart

namespace Lumii.Driver

variable {X : Type} {I : X → Type} [∀ x, Fintype (I x)]

theorem Circuit.row {A : Type} [Pack A] {a : X → A} {z : X → Plane} {r w v : X → ℝ}
    (hz : Circuit a z) (hr : Circuit a r) (hw : Circuit a w) (hv : Circuit a v) :
    Circuit a (fun x => (⟨(z x,r x),w x,v x⟩ : Input.Row)) := by
  intro j
  change Fin 5 at j
  fin_cases j
  · exact hz (0 : Fin 2)
  · exact hz (1 : Fin 2)
  · exact scalar.mp hr
  · exact scalar.mp hw
  · exact scalar.mp hv

private theorem entry_store (L : List Input.Row) :
    (⟨[],rows L,[],[]⟩ : Stacks).store 0 (fun _ => 0) = Store.start L := by
  unfold Quad.store Scan.mem Store.start
  congr 1
  funext j
  fin_cases j <;> rfl

private theorem exit_store (m : Scan.Mem) (r : Plane × ℝ)
    (hd : m.data = [r.1 0,r.1 1,r.2]) (ht : ∀ i, m.tape i = []) :
    m = (⟨words r,[],[],[]⟩ : Stacks).store m.pc m.reg := by
  have hr : words r = [r.1 0,r.1 1,r.2] := rfl
  have he : m.tape = ![[],[],[]] := by
    funext j
    rw [ht]
    fin_cases j <;> rfl
  rw [hr,← hd]
  exact congrArg (Store.mk m.pc m.reg m.data) he

/-- A clean three-word planar return can be linked above any saved operand suffix. -/
theorem invoke_run (M : Scan.Machine) (L : List Input.Row) (r : Plane × ℝ)
    (t b : ℕ) (s : List ℝ)
    (he : let m := M.step^[t] (Store.start L)
          M.rom.length ≤ m.pc ∧ m.data = [r.1 0,r.1 1,r.2] ∧ ∀ i, m.tape i = [])
    (hw : ∀ i, (M.step^[i] (Store.start L)).width ≤ b) :
    (call M).Runs ⟨s,rows L,[],[]⟩ ⟨words r ++ s,[],[],[]⟩ (t+31) (b+s.length+31) := by
  let m := M.step^[t] (Store.start L)
  refine call_run M ⟨[],rows L,[],[]⟩ ⟨words r,[],[],[]⟩ t b
    (pc := m.pc) (v := m.reg) he.1 ?_ s
  rw [entry_store]
  exact ⟨t,le_rfl,exit_store m r he.2.1 he.2.2,fun i _ => hw i⟩

theorem invoke_spec (z : (x : X) → I x → Plane) (q w v : (x : X) → I x → ℝ)
    (hp : ∀ x i, 0 < q x i) (hn : ∀ x i, 0 ≤ w x i ∧ 0 ≤ v x i)
    (L : X → List Input.Row)
    (hl : ∀ x, (L x).Perm (MachineCircles.tape (z x) (q x) (w x) (v x))) :
    Build.Executes 2 (len L) (fun x s => ⟨s,rows (L x),[],[]⟩)
      (fun x s => ⟨words (MachineCircles.answer (z x) (q x) (w x) (v x)) ++ s,[],[],[]⟩)
      (call Fast.solver) := by
  refine ⟨max MachineCircles.clock Fast.words + 31,fun x s => ?_⟩
  have hlen : len L x = Fintype.card (I x) := by
    simp only [len,(hl x).length_eq,MachineCircles.tape,Input.rows,List.length_map,
      Finset.length_toList,Finset.card_univ]
  have he := clean_exit (z x) (q x) (w x) (v x) (hp x) (hn x) (hl x)
  have hw := (MachineCircles.deadline_spec (z x) (q x) (w x) (v x) (hp x) (hn x) (hl x)).2
  have h := invoke_run Fast.solver (L x) (MachineCircles.answer (z x) (q x) (w x) (v x))
    (MachineCircles.clock * (Fintype.card (I x) + 1)^2) (Fast.words * (Fintype.card (I x) + 1))
    s he hw
  refine h.mono ?_ ?_
  · rw [hlen,Nat.add_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ (le_max_left _ _))
      (Nat.le_mul_of_pos_right _ (by positivity))
  · rw [hlen,Nat.add_mul,Nat.add_right_comm _ s.length]
    exact Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_right _ (le_max_right _ _))
      (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))) _

theorem invoke (z : (x : X) → I x → Plane) (q w v : (x : X) → I x → ℝ)
    (hp : ∀ x i, 0 < q x i) (hn : ∀ x i, 0 ≤ w x i ∧ 0 ≤ v x i)
    (L : X → List Input.Row)
    (hl : ∀ x, (L x).Perm (MachineCircles.tape (z x) (q x) (w x) (v x))) :
    Flow 2 (len L) (fun x s => ⟨s,rows (L x),[],[]⟩)
      (fun x s => ⟨words (MachineCircles.answer (z x) (q x) (w x) (v x)) ++ s,[],[],[]⟩) :=
  (invoke_spec z q w v hp hn L hl).flow

end Lumii.Driver
