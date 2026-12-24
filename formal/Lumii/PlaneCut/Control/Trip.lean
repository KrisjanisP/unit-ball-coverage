import Mathlib.Order.Iterate
import Mathlib.Data.Nat.Basic

namespace Lumii.PlaneCut.Control

/-- A bounded number of steps to `t`, with a size bound on the entire prefix. -/
def Trip {α : Type} (f : α → α) (size : α → ℕ) (s t : α) (n b : ℕ) :=
  ∃ k ≤ n, f^[k] s = t ∧ ∀ i ≤ k, size (f^[i] s) ≤ b

section
variable {α : Type} {f : α → α} {a : α → ℕ} {s t : α} {n m b c : ℕ}

theorem Trip.mono (h : Trip f a s t n b) (hn : n ≤ m) (hb : b ≤ c) :
    Trip f a s t m c := by
  obtain ⟨k,hk,e,w⟩ := h
  exact ⟨k,hk.trans hn,e,fun i hi => (w i hi).trans hb⟩

theorem Trip.refl (f : α → α) (a : α → ℕ) (x : α) :
    Trip f a x x 0 (a x) :=
  ⟨0,le_rfl,rfl,fun _ hi => by rw [Nat.eq_zero_of_le_zero hi]; exact le_rfl⟩

theorem Trip.before (s : α) (h : Trip f a (f s) t n b) :
    Trip f a s t (1+n) (max (a s) b) := by
  obtain ⟨k,hk,e,w⟩ := h
  refine ⟨k+1,by omega,e,?_⟩
  rintro (_|i) hi
  · exact le_max_left _ _
  exact (w i (by omega)).trans (le_max_right _ _)

theorem Trip.single (f : α → α) (a : α → ℕ) (s : α) :
    Trip f a s (f s) 1 (max (a s) (a (f s))) :=
  Trip.before s (Trip.refl f a (f s))

end

theorem Trip.join {α : Type} {f : α → α} {a : α → ℕ}
    {s t u : α} {n m b c : ℕ} (h : Trip f a s t n b) (h' : Trip f a t u m c) :
    Trip f a s u (n + m) (max b c) := by
  obtain ⟨j, hj, e, w⟩ := h
  obtain ⟨k, hk, e', w'⟩ := h'
  refine ⟨k + j, by omega, by rw [Function.iterate_add_apply, e, e'], ?_⟩
  intro i hi
  rcases le_or_gt i j with hij | hij
  · exact (w i hij).trans (le_max_left _ _)
  · rw [← Nat.sub_add_cancel hij.le, Function.iterate_add_apply, e]
    exact (w' (i - j) (by omega)).trans (le_max_right _ _)

/-- Replace each controller step by a batch of at most `C` scalar steps. -/
theorem Trip.refine {α β : Type} {f : α → α} {a : α → ℕ} {s t : α} {n b : ℕ}
    (h : Trip f a s t n b) (g : β → β) (z : β → ℕ) (embed : α → β) (C D : ℕ)
    (base : ∀ x, z (embed x) ≤ a x + D)
    (step : ∀ x, Trip g z (embed x) (embed (f x)) C (max (a x) (a (f x)) + D)) :
    Trip g z (embed s) (embed t) (C * n) (b + D) := by
  have run : ∀ (k : ℕ) (x : α), (∀ i ≤ k, a (f^[i] x) ≤ b) →
      Trip g z (embed x) (embed (f^[k] x)) (C * k) (b + D) := by
    intro k
    induction k with
    | zero =>
        intro x w
        have hx : a x ≤ b := w 0 le_rfl
        refine ⟨0, Nat.zero_le _, rfl, ?_⟩
        intro i hi
        rw [Nat.eq_zero_of_le_zero hi]
        exact (base x).trans (Nat.add_le_add_right hx D)
    | succ k ih =>
        intro x w
        have hx : a x ≤ b := w 0 (Nat.zero_le _)
        have hfx : a (f x) ≤ b := w 1 (Nat.succ_le_succ (Nat.zero_le k))
        have first : Trip g z (embed x) (embed (f x)) C (b + D) := by
          obtain ⟨j, hj, e, v⟩ := step x
          exact ⟨j, hj, e, fun i hi => (v i hi).trans (Nat.add_le_add_right (max_le hx hfx) D)⟩
        have tail := ih (f x) (fun i hi => by
          rw [← Function.iterate_succ_apply]
          exact w (i + 1) (Nat.succ_le_succ hi))
        rw [Function.iterate_succ_apply, Nat.mul_succ, Nat.add_comm (C * k) C]
        simpa only [max_self] using first.join tail
  obtain ⟨k, hk, e, w⟩ := h
  obtain ⟨j, hj, e', v⟩ := run k s w
  exact ⟨j, hj.trans (Nat.mul_le_mul_left C hk), by rw [e', e], v⟩

/-- Once a trip reaches a fixed point, it stays there without exceeding the size bound. -/
theorem Trip.extend {α : Type} {f : α → α} {a : α → ℕ} {s t : α} {n b : ℕ}
    (h : Trip f a s t n b) (halt : f t = t) :
    ∃ k ≤ n, (∀ i ≥ k, f^[i] s = t) ∧ (∀ i, a (f^[i] s) ≤ b) := by
  obtain ⟨k, hk, e, w⟩ := h
  have stays : ∀ i ≥ k, f^[i] s = t := by
    intro i hi
    rw [← Nat.sub_add_cancel hi, Function.iterate_add_apply, e]
    exact Function.iterate_fixed halt (i - k)
  refine ⟨k, hk, stays, ?_⟩
  intro i
  rcases le_or_gt i k with hi | hi
  · exact w i hi
  · rw [stays i hi.le, ← e]
    exact w k le_rfl

end Lumii.PlaneCut.Control
