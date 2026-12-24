import Lumii.Driver.Build.Ports
import Lumii.Driver.Build.Flow

/-!
Compile fixed-width header operations without inspecting the rows or the
saved words of suspended calls. `Cmd` records only the relocatable code.
-/

open Lumii.PlaneCut.Ram Lumii.PlaneCut.Ram.Rewrite

namespace Lumii.Driver.Build

structure Cmd (A B : Type) where
  part : Part

variable {X Y A B C D : Type}

def Cmd.seq (p : Cmd A B) (q : Cmd B C) : Cmd A C := ⟨p.part.seq q.part⟩

variable [Pack A] [Pack B] [Pack C] [Pack D]

def Cmd.Rep (p : Cmd A B) (k : ℕ) (a : X → A) (L : X → List D) (b : X → B) : Prop :=
  Does k a L b p.part

namespace Net

private def headerPorts (u : Net A B) : Net (A × Unit × Unit × Unit) (B × Unit × Unit × Unit) :=
  let i := Net.refl (A × Unit × Unit × Unit)
  (i.fst.trans u).pair i.snd

def header (u : Net A B) : Part := u.headerPorts.part

private def frameNet (u : Net A B) : Net (ℝ × A) (ℝ × B) :=
  let i := Net.refl (ℝ × A)
  i.fst.pair (i.snd.trans u)

def compute (u : Net A B) : Cmd A B := ⟨u.frameNet.header⟩

end Net

namespace Cmd

def keep (p : Cmd A B) : Cmd A (A × B) :=
  let i := Net.refl A
  let j := Net.refl (B × A)
  (i.pair i).compute.seq
    ((⟨p.part⟩ : Cmd (A × A) (B × A)).seq (j.snd.pair j.fst).compute)

def bind (p : Cmd A B) (q : Cmd (A × B) C) : Cmd A C := p.keep.seq q

def after (p : Cmd A B) (u : Net (A × B) C) : Cmd A C := p.bind u.compute

def before (p : Cmd B C) (u : Net A B) : Cmd A C := u.compute.seq p

def pair (p : Cmd A B) (q : Cmd A C) : Cmd A (B × C) :=
  let i := Net.refl (A × B)
  let j := Net.refl ((A × B) × C)
  p.bind ((q.before i.fst).after (j.fst.snd.pair j.snd))

end Cmd

variable {k j : ℕ} {a : X → A} {b : X → B} {z : X → C} {L : X → List D}

namespace Cmd.Rep

variable {p : Cmd A B}

theorem does (h : p.Rep k a L b) : Does k a L b p.part := h

theorem executes (h : p.Rep k a L b) : Executes k (len L) (layout a L) (layout b L) p.part := h

theorem pull (h : p.Rep k a L b) (f : Y → X) :
    p.Rep k (fun y => a (f y)) (fun y => L (f y)) (fun y => b (f y)) :=
  h.does.pull f

theorem weaken (h : p.Rep k a L b) (hk : k ≤ j) : p.Rep j a L b :=
  h.does.weaken hk

theorem congr (h : p.Rep k a L b) {w : X → B} (he : ∀ x, b x = w x) :
    p.Rep k a L w := h.does.congr he

theorem seq {q : Cmd B C} (h : p.Rep k a L b) (g : q.Rep k b L z) :
    (p.seq q).Rep k a L z :=
  h.does.seq g.does

end Cmd.Rep

namespace Net.Rep

theorem header {u : Net A B} (h : u.Rep a b) (L : X → List D) (k : ℕ) :
    Executes k (len L) (fun x s => ⟨words (a x) ++ s,rows (L x),[],[]⟩)
      (fun x s => ⟨words (b x) ++ s,rows (L x),[],[]⟩) u.header := by
  have i := Net.Rep.refl (fun x => (a x,(),(),()))
  have hh : u.headerPorts.Rep (fun x => (a x,(),(),())) (fun x => (b x,(),(),())) :=
    (i.fst.trans h).pair i.snd
  have hp := hh.ports_run
  refine ⟨20 + width A + u.header.size + width D,fun x s =>
    (hp x ⟨s,rows (L x),[],[]⟩).mono ?_ ?_⟩
  · exact le_trans (by simp only [Net.header]; omega)
      (Nat.le_mul_of_pos_right _ (by positivity))
  · simp only [Net.header,ports,Quad.join,words_unit,List.nil_append,Quad.size,List.length_append,
      words_length,rows_length,List.length_nil,len]
    rw [Nat.add_mul, Nat.mul_succ, Nat.mul_succ (width D)]
    omega

theorem compute {u : Net A B} (h : u.Rep a b) (L : X → List D) (k : ℕ) :
    u.compute.Rep k a L b := by
  have i := Net.Rep.refl (fun x => ((len L x : ℝ),a x))
  unfold Cmd.Rep Does layout frame
  simpa only [Net.compute,Net.frameNet,words_prod,words_real,List.cons_append,List.nil_append,len]
    using (i.fst.pair (i.snd.trans h)).header L k

end Net.Rep

namespace Cmd.Rep

variable {p : Cmd A B}

theorem keep (h : p.Rep k a L b) : p.keep.Rep k a L (fun x => (a x,b x)) := by
  have saved : (⟨p.part⟩ : Cmd (A × A) (B × A)).Rep k (fun x => (a x,a x)) L
      (fun x => (b x,a x)) := by
    have hs := h.executes.spare (fun x => words (a x)) (width A) (by
      intro x
      rw [words_length]
      exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
    unfold Cmd.Rep Does layout frame
    simpa only [layout,frame,words_prod,List.append_assoc] using hs
  have i := Net.Rep.refl a
  have j := Net.Rep.refl (fun x => (b x,a x))
  exact ((i.pair i).compute L k).seq (saved.seq ((j.snd.pair j.fst).compute L k))

theorem bind {q : Cmd (A × B) C} (h : p.Rep k a L b) (g : q.Rep k (fun x => (a x,b x)) L z) :
    (p.bind q).Rep k a L z := h.keep.seq g

theorem after {u : Net (A × B) C} (h : p.Rep k a L b) (g : u.Rep (fun x => (a x,b x)) z) :
    (p.after u).Rep k a L z := h.bind (g.compute L k)

theorem before {p : Cmd B C} {u : Net A B} (h : p.Rep k b L z) (g : u.Rep a b) :
    (p.before u).Rep k a L z := (g.compute L k).seq h

theorem pair {q : Cmd A C} (h : p.Rep k a L b) (g : q.Rep k a L z) :
    (p.pair q).Rep k a L (fun x => (b x,z x)) := by
  have i := Net.Rep.refl (fun x => (a x,b x))
  have j := Net.Rep.refl (fun x => ((a x,b x),z x))
  exact h.bind ((g.before i.fst).after (j.fst.snd.pair j.snd))

end Cmd.Rep
end Lumii.Driver.Build
