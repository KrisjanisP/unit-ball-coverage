import Lumii.Driver.Composition

/-! Uniform bounds for a specified relocatable block. -/

open Lumii.PlaneCut.Ram Lumii.PlaneCut.Ram.Rewrite
namespace Lumii.Driver.Build

variable {X Y A B C D : Type} [Pack A] [Pack B] [Pack C] [Pack D]

def Executes (k : ℕ) (n : X → ℕ) (u v : Layout X) (p : Part) : Prop :=
  ∃ c : ℕ, ∀ (x : X) (s : List ℝ),
    p.Runs (u x s) (v x s) (c * (n x + 1)^k) (c * (n x + 1) + s.length)

def Does (k : ℕ) (a : X → A) (L : X → List B) (z : X → C) (p : Part) : Prop :=
  Executes k (len L) (layout a L) (layout z L) p

variable {k j : ℕ} {n : X → ℕ} {u v w : Layout X} {p q : Part}

namespace Executes

theorem seq (h : Executes k n u v p) (g : Executes k n v w q) :
    Executes k n u w (p.seq q) := by
  obtain ⟨c,hp⟩ := h
  obtain ⟨d,hq⟩ := g
  refine ⟨c+d,fun x s => ((hp x s).join (hq x s)).mono ?_ ?_⟩
  · rw [Nat.add_mul]
  · rw [Nat.add_mul]
    omega

theorem weaken (h : Executes k n u v p) (hk : k ≤ j) : Executes j n u v p := by
  obtain ⟨c,hp⟩ := h
  exact ⟨c,fun x s => (hp x s).mono
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hk)) le_rfl⟩

theorem pull (h : Executes k n u v p) (f : Y → X) :
    Executes k (fun y => n (f y)) (fun y => u (f y)) (fun y => v (f y)) p := by
  obtain ⟨c,hp⟩ := h
  exact ⟨c,fun y => hp (f y)⟩

theorem congr (h : Executes k n u v p) {m : X → ℕ} {u' v' : Layout X}
    (hn : ∀ x, n x = m x) (hu : ∀ x s, u x s = u' x s) (hv : ∀ x s, v x s = v' x s) :
    Executes k m u' v' p := by
  rwa [← funext hn, ← funext (fun x => funext (hu x)), ← funext (fun x => funext (hv x))]

theorem spare (h : Executes k n u v p) (r : X → List ℝ) (c : ℕ)
    (hr : ∀ x, (r x).length ≤ c * (n x + 1)) :
    Executes k n (fun x s => u x (r x ++ s)) (fun x s => v x (r x ++ s)) p := by
  obtain ⟨d,hp⟩ := h
  refine ⟨d+c,fun x s => (hp x (r x ++ s)).mono ?_ ?_⟩
  · exact Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
  · rw [Nat.add_mul, List.length_append]
    have := hr x
    omega

theorem machine (h : Executes k n u v p) :
    ∃ c : ℕ, 0 < c ∧
      ∀ x, RunsOn (close p) (u x []) (v x []) (c * (n x + 1)^k) (c * (n x + 1)) := by
  obtain ⟨c,hp⟩ := h
  refine ⟨c+1,Nat.succ_pos _,fun x => close_run ((hp x []).mono ?_ ?_)⟩
  · exact Nat.mul_le_mul_right _ (Nat.le_succ c)
  · simpa only [List.length_nil, Nat.add_zero] using
      Nat.mul_le_mul_right (n x + 1) (Nat.le_succ c)

theorem flow (h : Executes k n u v p) : Flow k n u v := ⟨p,h⟩

end Executes

namespace Does

variable {a : X → A} {L : X → List B} {z : X → C}

theorem weaken (h : Does k a L z p) (hk : k ≤ j) : Does j a L z p :=
  Executes.weaken h hk

theorem pull (h : Does k a L z p) (f : Y → X) :
    Does k (fun y => a (f y)) (fun y => L (f y)) (fun y => z (f y)) p :=
  Executes.pull h f

theorem congr (h : Does k a L z p) {w : X → C} (he : ∀ x, z x = w x) :
    Does k a L w p := funext he ▸ h

theorem seq {y : X → D} (h : Does k a L z p) (g : Does k z L y q) :
    Does k a L y (p.seq q) := Executes.seq h g

theorem computes (h : Does k a L z p) : Computes k a L z := Executes.flow h

end Does
end Lumii.Driver.Build
