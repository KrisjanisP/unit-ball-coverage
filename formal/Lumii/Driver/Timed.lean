import Lumii.Driver.Header

/-!
Costs for calling a solver with arbitrary time and space functions.
Only one copy of its live-space budget is needed in a sequence or a
loop. The wrapper's own storage, including saved tapes, is linear.
-/

open Lumii.PlaneCut.Ram

namespace Lumii.Driver
noncomputable section

variable {X Y A B C D : Type} [Pack A] [Pack B] [Pack C] [Pack D]

def Timed (T S : ℕ → ℕ) (n : X → ℕ) (u v : Layout X) : Prop :=
  ∃ (p : Part) (c : ℕ), ∀ (x : X) (s : List ℝ),
    p.Runs (u x s) (v x s) (c * T (n x)) (S (n x) + c * (n x + 1) + s.length)

def Evaluates (T S : ℕ → ℕ) (a : X → A) (L : X → List B) (z : X → C) : Prop :=
  Timed T S (len L) (layout a L) (layout z L)

variable {T S : ℕ → ℕ} {n : X → ℕ} {u v w : Layout X} {k : ℕ}

theorem Flow.timed (h : Flow k n u v) (S : ℕ → ℕ) (ht : ∀ i, (i+1)^k ≤ T i) :
    Timed T S n u v := by
  obtain ⟨p,c,hp⟩ := h
  exact ⟨p,c,fun x s => (hp x s).mono (Nat.mul_le_mul_left _ (ht _)) (by omega)⟩

theorem Flow.linear (h : Flow 1 n u v) (S : ℕ → ℕ) (ht : ∀ i, i+1 ≤ T i) :
    Timed T S n u v :=
  h.timed S (by simpa only [pow_one] using ht)

namespace Timed

theorem power (h : Timed (fun i => (i+1)^k) (fun _ => 0) n u v) : Flow k n u v := by
  simpa only [Timed,Flow,Nat.zero_add] using h

theorem seq (h : Timed T S n u v) (g : Timed T S n v w) : Timed T S n u w := by
  obtain ⟨p,c,hp⟩ := h
  obtain ⟨q,d,hq⟩ := g
  refine ⟨p.seq q,c+d,fun x s => ((hp x s).join (hq x s)).mono ?_ ?_⟩
  · rw [Nat.add_mul]
  · rw [Nat.add_mul]
    omega

theorem congr (h : Timed T S n u v) {m : X → ℕ} {u' v' : Layout X}
    (hn : ∀ x, n x = m x) (hu : ∀ x s, u x s = u' x s) (hv : ∀ x s, v x s = v' x s) :
    Timed T S m u' v' := by
  rwa [← funext hn, ← funext (fun x => funext (hu x)), ← funext (fun x => funext (hv x))]

theorem spare (h : Timed T S n u v) (r : X → List ℝ) (c : ℕ)
    (hr : ∀ x, (r x).length ≤ c * (n x + 1)) :
    Timed T S n (fun x s => u x (r x ++ s)) (fun x s => v x (r x ++ s)) := by
  obtain ⟨p,d,hp⟩ := h
  refine ⟨p,d+c,fun x s => (hp x (r x ++ s)).mono ?_ ?_⟩
  · exact Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
  · rw [Nat.add_mul,List.length_append]
    have := hr x
    omega

end Timed

variable {a : X → A} {b : X → B} {z : X → C} {L : X → List D}

theorem Computes.linear (h : Computes 1 a L b) (S : ℕ → ℕ) (ht : ∀ i, i+1 ≤ T i) :
    Evaluates T S a L b := Flow.linear h S ht

theorem Circuit.timed (h : Circuit a b) (S : ℕ → ℕ) (ht : ∀ i, 0 < T i) (L : X → List D) :
    Evaluates T S a L b :=
  Flow.timed (h.compute L 0) S (fun i => by rw [pow_zero]; exact Nat.succ_le_of_lt (ht i))

namespace Evaluates

theorem pull (h : Evaluates T S a L b) (f : Y → X) :
    Evaluates T S (fun y => a (f y)) (fun y => L (f y)) (fun y => b (f y)) := by
  obtain ⟨p,c,hp⟩ := h
  exact ⟨p,c,fun y => hp (f y)⟩

theorem seq (h : Evaluates T S a L b) (g : Evaluates T S b L z) :
    Evaluates T S a L z := Timed.seq h g

theorem keep (h : Evaluates T S a L b) (ht : ∀ i, 0 < T i) :
    Evaluates T S a L (fun x => (a x,b x)) := by
  have saved : Evaluates T S (fun x => (a x,a x)) L (fun x => (b x,a x)) := by
    have hs := Timed.spare h (fun x => words (a x)) (width A) (by
      intro x
      rw [words_length]
      exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
    unfold Evaluates layout frame
    simpa only [layout,frame,words_prod,List.append_assoc] using hs
  have i := Circuit.refl (fun x => (b x,a x))
  exact (((Circuit.refl a).pair (Circuit.refl a)).timed S ht L).seq
    (saved.seq ((i.snd.pair i.fst).timed S ht L))

theorem after (h : Evaluates T S a L b) (g : Circuit (fun x => (a x,b x)) z)
    (ht : ∀ i, 0 < T i) : Evaluates T S a L z := (h.keep ht).seq (g.timed S ht L)

theorem before (h : Evaluates T S b L z) (g : Circuit a b) (ht : ∀ i, 0 < T i) :
    Evaluates T S a L z := (g.timed S ht L).seq h

end Evaluates
end
end Lumii.Driver
