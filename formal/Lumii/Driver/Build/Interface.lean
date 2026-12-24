import Lumii.Driver.Interface
import Lumii.Driver.Build.Stream

/-! Compile row conversion and close a specified block at the external interface. -/

open Lumii.PlaneCut.Ram Lumii.PlaneCut.Ram.Rewrite Lumii.Reduction

namespace Lumii.Driver.Build

variable {X A B C : Type} [Pack A] [Pack B] [Pack C]
  {n : X → ℕ} {a : X → A} {b : (x : X) → Fin (n x) → B}
  {c : (x : X) → Fin (n x) → C}

private def convertStep (u : Net (A × B) C) : Net (A × Unit × B) (C × Unit) :=
  let i := Net.refl (A × Unit × B)
  ((i.fst.pair i.snd.snd).trans u).pair (Net.unit (A × Unit × B))

def Net.convert (u : Net (A × B) C) : Part :=
  (convertStep u).remap

def Net.prepare (u : Net (A × B) C) : Part :=
  u.convert.seq (Net.unit A).compute.part

theorem convert {u : Net (A × B) C}
    (hc : u.Rep (fun t : Σ x, Fin (n x) => (a t.1,b t.1 t.2))
      (fun t => c t.1 t.2)) :
    Executes 1 n (layout a (tape (order n) b)) (layout a (tape (order n) c)) u.convert := by
  let view := fun t : Σ x, Fin (n x) => (a t.1,(),b t.1 t.2)
  have i := Net.Rep.refl view
  have h := Build.remap (u := convertStep u) (a := a) (p := fun _ _ => ()) (b := b)
    (c := c) (d := fun _ _ => ()) (order n)
    (((i.fst.pair i.snd.snd).trans hc).pair (Net.Rep.unit view))
  rw [saved_unit,saved_unit] at h
  exact h.congr (by simp [len,order]) (fun _ _ => rfl) (fun _ _ => rfl)

theorem prepare {u : Net (A × B) C}
    (hc : u.Rep (fun t : Σ x, Fin (n x) => (a t.1,b t.1 t.2))
      (fun t => c t.1 t.2)) :
    Executes 1 n (layout a (tape (order n) b)) (layout (blank X) (tape (order n) c)) u.prepare := by
  have done := (Net.Rep.unit a).compute (tape (order n) c) 1
  exact (Build.convert hc).seq
    (done.executes.congr (by simp [len,order]) (fun _ _ => rfl) (fun _ _ => rfl))

theorem external {k d : ℕ} {z : X → Vec d × ℝ} {f : (x : X) → Fin (n x) → Bool} {p : Part}
    (h : Executes k n (layout a (tape (order n) b))
      (fun x s => ⟨words (z x) ++ s,indices (f x),[],[]⟩) p) :
    ∃ C : ℕ, 0 < C ∧ ∀ x,
      RunsOn (close p) (start (a x) (b x))
        (finish (z x).1 (z x).2 ((List.finRange (n x)).filter (f x)))
        (C * (n x + 1)^k) (C * (n x + 1)) := by
  obtain ⟨C,hC,hM⟩ := h.machine
  refine ⟨C,hC,fun x => ?_⟩
  have he : layout a (tape (order n) b) x [] = start (a x) (b x) := by
    simp [layout,tape,order,frame,start]
  rw [← he]
  have ho : words (z x) ++ [] = List.ofFn (z x).1.ofLp ++ [(z x).2] := by
    rw [List.append_nil,← words_vec,← words_real,← words_prod]
  simpa only [ho,finish,indices] using hM x

end Lumii.Driver.Build
