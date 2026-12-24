import Lumii.Driver.Tape
import Lumii.Driver.Build.Stream
import Lumii.Driver.Build.Header

/-!
Compile tape accumulation and subroutine calls that preserve the caller's
rows as a protected suffix.
-/

open Lumii.PlaneCut.Ram Lumii.PlaneCut.Ram.Rewrite

namespace Lumii.Driver.Build

variable {X A B C H : Type} [Pack A] [Pack B] [Pack C] [Pack H]
  {I : X → Type} {a : X → A} {b : (x : X) → I x → B} {c : (x : X) → I x → C}
  {h : X → H} {k : ℕ}

private def accumulateStep (u : Net (A × H × B) H) :
    Net (A × H × Unit × B) (H × B × Unit) :=
  let i := Net.refl (A × H × Unit × B)
  let row := i.snd.snd.snd
  (((i.fst.pair (i.snd.fst.pair row)).trans u).pair
    (row.pair (Net.unit (A × H × Unit × B))))

def accumulateCode (i : Net A H) (u : Net (A × H × B) H) : Cmd A H :=
  let start := ((Net.refl A).pair i).compute
  let scan : Cmd (A × H) (A × H) := ⟨(accumulateStep u).stream⟩
  start.seq (scan.seq (Net.refl (A × H)).snd.compute)

private def backupMap (u : Net (A × B) C) : Net (A × Unit × B) (C × B) :=
  let i := Net.refl (A × Unit × B)
  ((i.fst.pair i.snd.snd).trans u).pair i.snd.snd

def Net.backup (u : Net (A × B) C) : Part :=
  (backupMap u).remap

private def recoverMap (A B C : Type) [Pack A] [Pack B] [Pack C] :
    Net (A × B × C) (B × Unit) :=
  (Net.refl (A × B × C)).snd.fst.pair (Net.unit (A × B × C))

def recoverCode (A B C : Type) [Pack A] [Pack B] [Pack C] : Part :=
  (recoverMap A B C).remap

def Cmd.onTape (p : Cmd A H) (u : Net (A × B) C) : Cmd A H :=
  ⟨u.backup.seq (p.part.seq (recoverCode H B C))⟩

def restoreCode (B H : Type) [Pack B] [Pack H] (p : Part) : Cmd Unit H :=
  let i := Net.refl (H × ℝ)
  ⟨(Net.refl (Unit × B)).snd.backup.seq
    (p.seq ((i.snd.pair i.fst).header.seq (recoverCode H B Unit)))⟩

theorem accumulate {i : Net A H} {u : Net (A × H × B) H}
    (L : (x : X) → List (I x)) (step : (x : X) → H → I x → H)
    (init : i.Rep a h)
    (hc : u.Rep (fun t : Σ x, H × I x => (a t.1,t.2.1,b t.1 t.2.2))
      (fun t => step t.1 t.2.1 t.2.2)) :
    (accumulateCode i u).Rep 1 a (tape L b) (fun x => (L x).foldl (step x) (h x)) := by
  have hr := Build.stream (u := accumulateStep u) L a h
    (fun _ _ => ()) b b (fun _ _ => ()) step (by
      let view := fun t : Σ x, H × I x => (a t.1,t.2.1,(),b t.1 t.2.2)
      have v := Net.Rep.refl view
      have j := v.fst.pair (v.snd.fst.pair v.snd.snd.snd)
      exact (j.trans hc).pair (v.snd.snd.snd.pair (Net.Rep.unit view)))
  rw [saved_unit,saved_unit] at hr
  have v := Net.Rep.refl (fun x => (a x,(L x).foldl (step x) (h x)))
  exact Executes.seq (((Net.Rep.refl a).pair init).compute (tape L b) 1).executes
    (Executes.seq hr (v.snd.compute (tape L b) 1).executes)

theorem backup {u : Net (A × B) C} (L : (x : X) → List (I x))
    (hc : u.Rep (fun t : Σ x, I x => (a t.1,b t.1 t.2)) (fun t => c t.1 t.2)) :
    Executes 1 (len (tape L b)) (layout a (tape L b)) (saved a (tape L c) (tape L b))
      u.backup := by
  let view := fun t : Σ x, I x => (a t.1,(),b t.1 t.2)
  have v := Net.Rep.refl view
  have r := Build.remap (u := backupMap u) (a := a) (p := fun _ _ => ())
    (b := b) (c := c) (d := b) L (((v.fst.pair v.snd.snd).trans hc).pair v.snd.snd)
  rwa [saved_unit] at r

theorem recover (L : (x : X) → List (I x)) (a : X → A)
    (b : (x : X) → I x → B) (c : (x : X) → I x → C) :
    Executes 1 (len (tape L b)) (saved a (tape L c) (tape L b)) (layout a (tape L b))
      (recoverCode A B C) := by
  let view := fun t : Σ x, I x => (a t.1,b t.1 t.2,c t.1 t.2)
  have v := Net.Rep.refl view
  have r := Build.remap (u := recoverMap A B C) (a := a) (p := b) (b := c) (c := b)
    (d := fun _ _ => ()) L (v.snd.fst.pair (Net.Rep.unit view))
  rw [saved_unit] at r
  exact r.congr (by simp [len]) (fun _ _ => rfl) (fun _ _ => rfl)

theorem onTape {p : Cmd A H} {u : Net (A × B) C}
    (L : (x : X) → List (I x)) (hk : 1 ≤ k)
    (hsub : p.Rep k a (tape L c) h)
    (hc : u.Rep (fun t : Σ x, I x => (a t.1,b t.1 t.2)) (fun t => c t.1 t.2)) :
    (p.onTape u).Rep k a (tape L b) h := by
  have r := hsub.executes.spare (fun x => rows (tape L b x)) (width B) (by
    intro x
    simp only [len,rows_length,tape_length,Nat.mul_succ]
    omega)
  refine Executes.seq ((backup L hc).weaken hk)
    (Executes.seq ?_ ((recover L h b c).weaken hk))
  exact r.congr (by simp [len]) (fun _ _ => rfl) (fun _ _ => rfl)

/-- Restore a row tape after a subprogram that consumes every input row.
The subprogram starts with no header and leaves just its result. -/
theorem restore {p : Part} (L : (x : X) → List (I x)) (hk : 1 ≤ k)
    (hr : Executes k (len (tape L b)) (fun x s => ⟨s,rows (tape L b x),[],[]⟩)
      (fun x s => ⟨words (h x) ++ s,[],[],[]⟩) p) :
    (restoreCode B H p).Rep k (blank X) (tape L b) h := by
  let V := tape L b
  let U := tape L (fun _ _ => ())
  let n (x : X) := ((V x).length : ℝ)
  let head := fun x => (h x,n x)
  have k₁ := backup (a := blank X) (b := b) (c := b) L
    (Net.Rep.refl (fun t : Σ x, I x => ((),b t.1 t.2))).snd
  have k₂ := hr.spare (fun x => n x :: rows (V x)) (1 + width B) (by
    intro x
    simp only [List.length_cons,rows_length,V,len,Nat.add_mul,one_mul,Nat.mul_succ]
    omega)
  have i := Net.Rep.refl head
  have k₃ := ((i.snd.pair i.fst).header U k).spare (fun x => rows (V x)) (width B) (by
    intro x
    simp only [rows_length,V,U,len,tape_length,Nat.mul_succ]
    omega)
  have k₄ := recover L h b (fun _ _ => ())
  refine Executes.seq (k₁.weaken hk) (Executes.seq (v := fun x s =>
    ⟨words (h x) ++ (n x :: (rows (V x) ++ s)),[],[],[]⟩) ?_
    (Executes.seq ?_ (k₄.weaken hk)))
  · exact k₂.congr (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
  · refine k₃.congr (by simp [len,U]) ?_ ?_
    · intros
      simp [head,U]
    · intros
      simp [head,U,saved,frame,n,V]

end Lumii.Driver.Build
