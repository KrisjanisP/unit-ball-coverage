import Lumii.Driver.Labels
import Lumii.Driver.Run

/-!
The external interface has a length, a fixed number of header
words and a tape of rows. The result is a vector, a score and the list
of successful labels. Both auxiliary tapes are empty at exit.
-/

open Lumii.PlaneCut.Ram.Scan Lumii.PlaneCut.Ram.Rewrite Lumii.Reduction

namespace Lumii.Driver
noncomputable section

variable {X A B C : Type} [Pack A] [Pack B] [Pack C]
  {n : X → ℕ} {a : X → A} {b : (x : X) → Fin (n x) → B}
  {c : (x : X) → Fin (n x) → C}

def start {m : ℕ} (h : A) (v : Fin m → B) : Stacks :=
  ⟨(m : ℝ) :: words h,rows ((List.finRange m).map v),[],[]⟩

def finish {d m : ℕ} (y : Vec d) (v : ℝ) (L : List (Fin m)) : Stacks :=
  ⟨List.ofFn y.ofLp ++ [v],L.map (fun i => (i.val:ℝ)),[],[]⟩

theorem convert (hc : Circuit (fun t : Σ x, Fin (n x) => (a t.1,b t.1 t.2))
    (fun t => c t.1 t.2)) :
    Flow 1 n (layout a (tape (order n) b)) (layout a (tape (order n) c)) := by
  let view := fun t : Σ x, Fin (n x) => (a t.1,(),b t.1 t.2)
  have i := Circuit.refl view
  have h := remap (a := a) (p := fun _ _ => ()) (b := b) (c := c) (d := fun _ _ => ())
    (order n) (((i.fst.pair i.snd.snd).trans hc).pair (Circuit.unit view))
  rw [saved_unit,saved_unit] at h
  exact h.congr (by simp [len,order]) (fun _ _ => rfl) (fun _ _ => rfl)

theorem prepare (hc : Circuit (fun t : Σ x, Fin (n x) => (a t.1,b t.1 t.2))
    (fun t => c t.1 t.2)) :
    Flow 1 n (layout a (tape (order n) b)) (layout (blank X) (tape (order n) c)) := by
  have done := (Circuit.unit a).compute (tape (order n) c) 1
  exact (convert (a := a) (b := b) (c := c) hc).seq
    (Flow.congr done (by simp [len,order]) (fun _ _ => rfl) (fun _ _ => rfl))

theorem external {k d : ℕ} {z : X → Vec d × ℝ} {f : (x : X) → Fin (n x) → Bool}
    (h : Flow k n (layout a (tape (order n) b))
      (fun x s => ⟨words (z x) ++ s,indices (f x),[],[]⟩)) :
    ∃ (M : Machine) (C : ℕ), 0 < C ∧ ∀ x,
      RunsOn M (start (a x) (b x))
        (finish (z x).1 (z x).2 ((List.finRange (n x)).filter (f x)))
        (C * (n x + 1)^k) (C * (n x + 1)) := by
  obtain ⟨M,C,hC,hM⟩ := h.machine
  refine ⟨M,C,hC,fun x => ?_⟩
  have he : layout a (tape (order n) b) x [] = start (a x) (b x) := by
    simp [layout,tape,order,frame,start]
  rw [← he]
  have ho : words (z x) ++ [] = List.ofFn (z x).1.ofLp ++ [(z x).2] := by
    rw [List.append_nil,← words_vec,← words_real,← words_prod]
  simpa only [ho,finish,indices] using hM x

end
end Lumii.Driver
