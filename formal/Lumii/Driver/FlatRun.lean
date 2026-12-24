import Lumii.Driver.Flat
import Lumii.Driver.PrimitivePlacement

/-!
Project a safe primitive run onto a fixed vector of instructions. Every
step uses the flat ROM, including the self-loop at its unique stop.
-/

open Lumii.PlaneCut.Ram.Scan Lumii.PlaneCut.Ram.Rewrite

namespace Lumii.Driver.Addressed.Primitive.Flat
noncomputable section

variable {b : ℕ}

def Trace (r : ROM) (x : Store b) (f : ℕ → State r.size b) : Prop :=
  f 0 = ⟨r.start,x⟩ ∧ ∀ i, Step r (f i) (f (i+1))

theorem Trace.unique {r : ROM} {x : Store b} {f g : ℕ → State r.size b}
    (hf : Trace r x f) (hg : Trace r x g) : f = g := by
  funext i
  induction i with
  | zero => exact hf.1.trans hg.1.symm
  | succ i ih =>
    have h := hf.2 i
    rw [ih] at h
    exact h.deterministic (hg.2 i)

/-- The store contains the data, not the logical program counter. -/
theorem represents_pc {x : Store b} {v : Stacks} {w : Reg} {pc : ℕ}
    (h : x.Represents (v.store pc w)) (pc' : ℕ) : x.Represents (v.store pc' w) := by
  simpa only [Store.Represents,Store.port,Port.Represents,Port.extend,Addressed.State.Fits,
    Addressed.State.decode,view,Quad.store,mem,Logical.mk.injEq,eq_self] using h

def Runs (r : ROM) (u v : Stacks) (t b : ℕ) : Prop :=
  let init := u.store 0 (fun _ => 0)
  (∀ i : Fin r.size, r.code[i] = .stop ↔ i = r.stop) ∧
  (∀ unused tmp addr, (cut b (input (load init unused) tmp addr)).Represents init) ∧
  ∀ x : Store b, x.Represents init →
    ∃ f, Trace r x f ∧ (∀ i, Safe r (f i)) ∧
      ∃ j ≤ t, ∃ w, (f j).pc = r.stop ∧ (f j).file.Represents (v.store 0 w) ∧
        ∀ i ≥ j, f i = f j

theorem flatten_runs {p : Program} {u v : Stacks} {t : ℕ} (h : Primitive.Runs p u v t b) :
    Runs (flatten p) u v t b := by
  refine ⟨stop_iff p,h.1,?_⟩
  intro x hx
  obtain ⟨⟨j,hj,w,he,ho,hs⟩,ha⟩ := h.2 x hx
  let f := fun i : ℕ => project p ((tick p)^[i] (entry p 0 x))
  have hr (i : ℕ) := project_reachable p 0 x i (ha i)
  refine ⟨f,⟨project_entry p x,?_⟩,fun i => (hr i).1,j,hj,w,project_exit p he,
    represents_pc ho 0,fun i hi => congrArg (project p) (hs i hi)⟩
  intro i
  unfold f
  rw [Function.iterate_succ_apply']
  exact (hr i).2

theorem compiled {M : Machine} {u v : Stacks} {t : ℕ} (h : RunsOn M u v t b) :
    Runs (flatten (compile M)) u v (23*t) b :=
  flatten_runs (Primitive.compiled h)

theorem rom_size (M : Machine) : (flatten (compile M)).size ≤ 1 + 29 * M.rom.length :=
  compile_controls M

end
end Lumii.Driver.Addressed.Primitive.Flat
