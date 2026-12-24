import Lumii.Driver.Arithmetic

/-!
Explicit syntax for packed circuits and threshold tests. Only the `Rep`
predicates refer to the indexed input family and the intended result.
-/

open Lumii.PlaneCut.Ram Lumii.Reduction

namespace Lumii.Driver.Build

structure Net (A B : Type) [Pack A] [Pack B] where
  code : Fin (width B) → Expr (width A)

structure Guard (A : Type) [Pack A] where
  code : Expr (width A)

variable {X Y A B C : Type} [Pack A] [Pack B] [Pack C] {d : ℕ}

def Net.Rep (u : Net A B) (a : X → A) (b : X → B) : Prop :=
  ∀ j x, (u.code j).val (fields (a x)) = fields (b x) j

def Guard.Rep (u : Guard A) (a : X → A) (p : X → Prop) : Prop :=
  ∀ x, u.code.yes (fields (a x)) ↔ p x

namespace Net

def refl (A : Type) [Pack A] : Net A A := ⟨.load⟩

def unit (A : Type) [Pack A] : Net A Unit := ⟨Fin.elim0⟩

def trans (u : Net A B) (v : Net B C) : Net A C :=
  ⟨fun j => (v.code j).plug u.code⟩

def pair (u : Net A B) (v : Net A C) : Net A (B × C) :=
  ⟨Fin.append u.code v.code⟩

def fst (u : Net A (B × C)) : Net A B := ⟨fun j => u.code (Fin.castAdd (width C) j)⟩

def snd (u : Net A (B × C)) : Net A C := ⟨fun j => u.code (Fin.natAdd (width B) j)⟩

def scalar (e : Expr (width A)) : Net A ℝ := ⟨fun _ => e⟩

def get (u : Net A ℝ) : Expr (width A) := u.code ⟨0,by simp⟩

def vec (u : Fin d → Net A ℝ) : Net A (Vec d) := ⟨fun i => (u i).get⟩

def coord (u : Net A (Vec d)) (i : Fin d) : Net A ℝ := scalar (u.code i)

namespace Rep

variable {a : X → A} {b : X → B} {c : X → C} {u : Net A B}

theorem circuit (h : u.Rep a b) : Circuit a b := fun j => ⟨u.code j,h j⟩

theorem refl (a : X → A) : (Net.refl A).Rep a a := fun _ _ => rfl

theorem unit (a : X → A) : (Net.unit A).Rep a (fun _ => ()) := fun j => Fin.elim0 j

theorem trans {v : Net B C} (h : u.Rep a b) (g : v.Rep b c) : (u.trans v).Rep a c := by
  intro j x
  change ((v.code j).plug u.code).val _ = _
  rw [Expr.val_plug]
  exact (congrArg (v.code j).val (funext fun i => h i x)).trans (g j x)

theorem pull (h : u.Rep a b) (f : Y → X) :
    u.Rep (fun x => a (f x)) (fun x => b (f x)) := fun j x => h j (f x)

theorem congr (h : u.Rep a b) {g : X → B} (he : ∀ x, b x = g x) : u.Rep a g :=
  funext he ▸ h

theorem pair {v : Net A C} (h : u.Rep a b) (g : v.Rep a c) :
    (u.pair v).Rep a (fun x => (b x,c x)) := by
  intro j x
  change (Fin.append u.code v.code j).val _ = Fin.append (fields (b x)) (fields (c x)) j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) (show Fin (width B + width C) from j)
  · rw [Fin.append_left,Fin.append_left]; exact h i x
  · rw [Fin.append_right,Fin.append_right]; exact g i x

theorem fst {v : Net A (B × C)} {p : X → B × C} (h : v.Rep a p) :
    v.fst.Rep a (fun x => (p x).1) :=
  fun j x => (h (Fin.castAdd (width C) j) x).trans (Fin.append_left ..)

theorem snd {v : Net A (B × C)} {p : X → B × C} (h : v.Rep a p) :
    v.snd.Rep a (fun x => (p x).2) :=
  fun j x => (h (Fin.natAdd (width B) j) x).trans (Fin.append_right ..)

theorem scalar {v : Net A ℝ} {f : X → ℝ} :
    v.Rep a f ↔ ∀ x, v.get.val (fields (a x)) = f x := by
  refine ⟨fun h => h ⟨0,by simp⟩,fun h j => ?_⟩
  have hj : j = (⟨0,by simp⟩ : Fin (width ℝ)) := Fin.eq_zero (show Fin 1 from j)
  rw [hj]
  exact h

theorem vec {v : Fin d → Net A ℝ} {f : X → Vec d}
    (h : ∀ i, (v i).Rep a (fun x => f x i)) : (Net.vec v).Rep a f :=
  fun i => scalar.mp (h i)

theorem coord {v : Net A (Vec d)} {f : X → Vec d} (h : v.Rep a f) (i : Fin d) :
    (v.coord i).Rep a (fun x => f x i) := scalar.mpr (h i)

end Rep
end Net

namespace Guard.Rep

variable {a : X → A} {p q : X → Prop} {u : Guard A}

theorem test (h : u.Rep a p) : Test a p := ⟨u.code,h⟩

theorem congr (h : u.Rep a p) (he : ∀ x, p x ↔ q x) : u.Rep a q :=
  fun x => (h x).trans (he x)

theorem pull (h : u.Rep a p) (f : Y → X) :
    u.Rep (fun x => a (f x)) (fun x => p (f x)) := fun x => h (f x)

end Guard.Rep
end Lumii.Driver.Build
