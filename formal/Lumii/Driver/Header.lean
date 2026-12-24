import Lumii.Driver.Ports
import Lumii.Driver.Flow

/-!
Transform a fixed-width header while preserving the rows and suspended
calls. A saved copy of the input header lets a later call use both the
input and the result of an earlier one.
-/

namespace Lumii.Driver
noncomputable section
open Lumii.PlaneCut.Ram.Rewrite

variable {X A B C D : Type} [Pack A] [Pack B] [Pack C] [Pack D]
  {k : ℕ} {a : X → A} {b : X → B} {z : X → C} {L : X → List D}

theorem header (h : Circuit a b) (L : X → List D) (k : ℕ) :
    Flow k (len L) (fun x s => ⟨words (a x) ++ s,rows (L x),[],[]⟩)
      (fun x s => ⟨words (b x) ++ s,rows (L x),[],[]⟩) := by
  have i := Circuit.refl (fun x => (a x,(),(),()))
  obtain ⟨p,hp⟩ := ports_run ((i.fst.trans h).pair i.snd)
  refine ⟨p,20 + width A + p.size + width D,fun x s =>
    (hp x ⟨s,rows (L x),[],[]⟩).mono ?_ ?_⟩
  · exact le_trans (by omega) (Nat.le_mul_of_pos_right _ (by positivity))
  · simp only [ports,Quad.join,words_unit,List.nil_append,Quad.size,List.length_append,
      words_length,rows_length,List.length_nil,len]
    rw [Nat.add_mul, Nat.mul_succ, Nat.mul_succ (width D)]
    omega

theorem Circuit.compute (h : Circuit a b) (L : X → List D) (k : ℕ) :
    Computes k a L b := by
  have i := Circuit.refl (fun x => ((len L x : ℝ),a x))
  unfold Computes layout frame
  simpa only [words_prod,words_real,List.cons_append,List.nil_append,len]
    using header (i.fst.pair (i.snd.trans h)) L k

theorem Computes.keep (h : Computes k a L z) :
    Computes k a L (fun x => (a x,z x)) := by
  have saved : Computes k (fun x => (a x,a x)) L (fun x => (z x,a x)) := by
    have hs := Flow.spare h (fun x => words (a x)) (width A) (by
      intro x
      rw [words_length]
      exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
    unfold Computes layout frame
    simpa only [layout,frame,words_prod,List.append_assoc] using hs
  have i := Circuit.refl (fun x => (z x,a x))
  exact (((Circuit.refl a).pair (Circuit.refl a)).compute L k).seq
    (saved.seq ((i.snd.pair i.fst).compute L k))

theorem Computes.bind (h : Computes k a L b) (g : Computes k (fun x => (a x,b x)) L z) :
    Computes k a L z := h.keep.seq g

theorem Computes.after (h : Computes k a L b) (g : Circuit (fun x => (a x,b x)) z) :
    Computes k a L z := h.bind (g.compute L k)

theorem Computes.before (h : Computes k b L z) (g : Circuit a b) :
    Computes k a L z := (g.compute L k).seq h

theorem Computes.pair (h : Computes k a L b) (g : Computes k a L z) :
    Computes k a L (fun x => (b x,z x)) := by
  have i := Circuit.refl (fun x => (a x,b x))
  have j := Circuit.refl (fun x => ((a x,b x),z x))
  exact h.bind ((g.before i.fst).after (j.fst.snd.pair j.snd))

end
end Lumii.Driver
