import Lumii.Driver.Pack
import Lumii.PlaneCut.Ram.Part.Transfer

/-!
Uniform bounds. `Flow` fixes the same relocatable instruction
block and the same constant for every input, regardless of length. The
extra list `s` contains protected operand words of suspended calls.
-/

open Lumii.PlaneCut.Ram Lumii.PlaneCut.Ram.Rewrite
namespace Lumii.Driver
noncomputable section

variable {X Y A B C D : Type} [Pack A] [Pack B] [Pack C] [Pack D]

abbrev Layout (X : Type) := X → List ℝ → Stacks

def Flow (k : ℕ) (n : X → ℕ) (u v : Layout X) : Prop :=
  ∃ (p : Part) (c : ℕ), ∀ (x : X) (s : List ℝ),
    p.Runs (u x s) (v x s) (c * (n x + 1)^k) (c * (n x + 1) + s.length)

def frame (a : A) (L : List B) (s : List ℝ) : Stacks :=
  ⟨(L.length:ℝ) :: (words a ++ s),rows L,[],[]⟩

def layout (a : X → A) (L : X → List B) : Layout X := fun x => frame (a x) (L x)
def len (L : X → List B) : X → ℕ := fun x => (L x).length

def Computes (k : ℕ) (a : X → A) (L : X → List B) (z : X → C) : Prop :=
  Flow k (len L) (layout a L) (layout z L)

variable {k j : ℕ} {n : X → ℕ} {u v w : Layout X}

namespace Flow

theorem seq (h : Flow k n u v) (g : Flow k n v w) : Flow k n u w := by
  obtain ⟨p,c,hp⟩ := h
  obtain ⟨q,d,hq⟩ := g
  refine ⟨p.seq q,c+d,fun x s => ((hp x s).join (hq x s)).mono ?_ ?_⟩
  · rw [Nat.add_mul]
  · rw [Nat.add_mul]
    omega

theorem weaken (h : Flow k n u v) (hk : k ≤ j) : Flow j n u v := by
  obtain ⟨p,c,hp⟩ := h
  exact ⟨p,c,fun x s => (hp x s).mono
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hk)) le_rfl⟩

theorem pull (h : Flow k n u v) (f : Y → X) :
    Flow k (fun y => n (f y)) (fun y => u (f y)) (fun y => v (f y)) := by
  obtain ⟨p,c,hp⟩ := h
  exact ⟨p,c,fun y => hp (f y)⟩

theorem congr (h : Flow k n u v) {m : X → ℕ} {u' v' : Layout X}
    (hn : ∀ x, n x = m x) (hu : ∀ x s, u x s = u' x s) (hv : ∀ x s, v x s = v' x s) :
    Flow k m u' v' := by
  rwa [← funext hn, ← funext (fun x => funext (hu x)), ← funext (fun x => funext (hv x))]

theorem spare (h : Flow k n u v) (r : X → List ℝ) (c : ℕ)
    (hr : ∀ x, (r x).length ≤ c * (n x + 1)) :
    Flow k n (fun x s => u x (r x ++ s)) (fun x s => v x (r x ++ s)) := by
  obtain ⟨p,d,hp⟩ := h
  refine ⟨p,d+c,fun x s => (hp x (r x ++ s)).mono ?_ ?_⟩
  · exact Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
  · rw [Nat.add_mul, List.length_append]
    have := hr x
    omega

end Flow

namespace Computes

variable {a : X → A} {L : X → List B} {z : X → C}

theorem weaken (h : Computes k a L z) (hk : k ≤ j) : Computes j a L z :=
  Flow.weaken h hk

theorem pull (h : Computes k a L z) (f : Y → X) :
    Computes k (fun y => a (f y)) (fun y => L (f y)) (fun y => z (f y)) :=
  Flow.pull h f

theorem congr (h : Computes k a L z) {w : X → C} (he : ∀ x, z x = w x) :
    Computes k a L w := funext he ▸ h

theorem seq {y : X → D} (h : Computes k a L z) (g : Computes k z L y) :
    Computes k a L y := Flow.seq h g

end Computes
end
end Lumii.Driver
