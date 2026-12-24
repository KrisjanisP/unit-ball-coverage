import Lumii.Driver.Build.Net

/-!
Scalar arithmetic and tests on explicit nets. A guard tests the threshold
one; `Guard.decide` normalizes the result to a packed Boolean.
-/

open Lumii.PlaneCut.Ram

namespace Lumii.Driver.Build

variable {A B X : Type} [Pack A] [Pack B] {a : X → A} {d : ℕ}

namespace Guard

def not (u : Guard A) : Guard A := ⟨u.code.strict .one⟩

def and (u v : Guard A) : Guard A := ⟨u.code.both v.code⟩

def or (u v : Guard A) : Guard A := ⟨u.code.either v.code⟩

def cond (u : Guard A) (v w : Net A B) : Net A B :=
  ⟨fun j => .le .one u.code (v.code j) (w.code j)⟩

namespace Rep

variable {u v : Guard A} {p q : X → Prop}

theorem not (hp : u.Rep a p) : u.not.Rep a (fun x => ¬ p x) := by
  intro x
  refine Iff.trans ?_ (not_congr (hp x))
  rw [Guard.not,Expr.yes_strict,Expr.val,Expr.yes,not_le]

theorem and (hp : u.Rep a p) (hq : v.Rep a q) :
    (u.and v).Rep a (fun x => p x ∧ q x) := by
  intro x
  rw [Guard.and,Expr.yes_both,hp,hq]

theorem or (hp : u.Rep a p) (hq : v.Rep a q) :
    (u.or v).Rep a (fun x => p x ∨ q x) := by
  intro x
  rw [Guard.or,Expr.yes_either,hp,hq]

theorem cond [DecidablePred p] {v w : Net A B} {f g : X → B} (hp : u.Rep a p)
    (hf : v.Rep a f) (hg : w.Rep a g) :
    (u.cond v w).Rep a (fun x => if p x then f x else g x) := by
  intro j x
  have h : 1 ≤ u.code.val (fields (a x)) ↔ p x := hp x
  simp only [Guard.cond,Expr.val,h,hf j,hg j]
  split <;> rfl

end Rep
end Guard

namespace Net

def zero (A : Type) [Pack A] : Net A ℝ := scalar .zero

def one (A : Type) [Pack A] : Net A ℝ := scalar .one

def add (u v : Net A ℝ) : Net A ℝ := scalar (u.get.add v.get)

def sub (u v : Net A ℝ) : Net A ℝ := scalar (u.get.sub v.get)

def neg (u : Net A ℝ) : Net A ℝ := (zero A).sub u

def mul (u v : Net A ℝ) : Net A ℝ := scalar (u.get.mul v.get)

def div (u v : Net A ℝ) : Net A ℝ := scalar (u.get.div v.get)

def inv (u : Net A ℝ) : Net A ℝ := (one A).div u

def sq (u : Net A ℝ) : Net A ℝ := u.mul u

def sqrt (u : Net A ℝ) : Net A ℝ := scalar u.get.root

def sum (f : Fin d → Net A ℝ) : Net A ℝ :=
  ((List.finRange d).map f).foldr add (zero A)

def le (u v : Net A ℝ) : Guard A := ⟨u.get.weak v.get⟩

def lt (u v : Net A ℝ) : Guard A := ⟨u.get.strict v.get⟩

def eq (u v : Net A ℝ) : Guard A := (u.le v).and (v.le u)

def max (u v : Net A ℝ) : Net A ℝ := (u.le v).cond v u

def abs (u : Net A ℝ) : Net A ℝ := u.max u.neg

def isTrue (u : Net A Bool) : Guard A := ⟨u.code ⟨0,by simp⟩⟩

def bool (A : Type) [Pack A] (b : Bool) : Net A Bool := ⟨fun _ => if b then .one else .zero⟩

namespace Rep

variable {u v : Net A ℝ} {f g : X → ℝ}

theorem zero (a : X → A) : (Net.zero A).Rep a (fun _ => (0 : ℝ)) :=
  scalar.mpr fun _ => rfl

theorem one (a : X → A) : (Net.one A).Rep a (fun _ => (1 : ℝ)) :=
  scalar.mpr fun _ => rfl

theorem add (hf : u.Rep a f) (hg : v.Rep a g) : (u.add v).Rep a (fun x => f x + g x) :=
  scalar.mpr fun x => congrArg₂ (· + ·) (scalar.mp hf x) (scalar.mp hg x)

theorem sub (hf : u.Rep a f) (hg : v.Rep a g) : (u.sub v).Rep a (fun x => f x - g x) :=
  scalar.mpr fun x => congrArg₂ (· - ·) (scalar.mp hf x) (scalar.mp hg x)

theorem neg (hf : u.Rep a f) : u.neg.Rep a (fun x => -f x) :=
  ((zero a).sub hf).congr fun x => zero_sub (f x)

theorem mul (hf : u.Rep a f) (hg : v.Rep a g) : (u.mul v).Rep a (fun x => f x * g x) :=
  scalar.mpr fun x => congrArg₂ (· * ·) (scalar.mp hf x) (scalar.mp hg x)

theorem div (hf : u.Rep a f) (hg : v.Rep a g) : (u.div v).Rep a (fun x => f x / g x) :=
  scalar.mpr fun x => congrArg₂ (· / ·) (scalar.mp hf x) (scalar.mp hg x)

theorem inv (hf : u.Rep a f) : u.inv.Rep a (fun x => (f x)⁻¹) :=
  ((one a).div hf).congr fun x => one_div (f x)

theorem sq (hf : u.Rep a f) : u.sq.Rep a (fun x => f x ^ 2) :=
  (hf.mul hf).congr fun x => (pow_two (f x)).symm

theorem sqrt (hf : u.Rep a f) : u.sqrt.Rep a (fun x => Real.sqrt (f x)) :=
  scalar.mpr fun x => congrArg Real.sqrt (scalar.mp hf x)

private theorem sum_list {g : Fin d → Net A ℝ} {f : X → Fin d → ℝ}
    (h : ∀ i, (g i).Rep a (fun x => f x i)) (l : List (Fin d)) :
    ((l.map g).foldr Net.add (Net.zero A)).Rep a (fun x => (l.map (f x)).sum) := by
  induction l with
  | nil => exact zero a
  | cons i l ih =>
    simp only [List.map_cons,List.foldr_cons,List.sum_cons]
    exact (h i).add ih

theorem sum {g : Fin d → Net A ℝ} {f : X → Fin d → ℝ}
    (h : ∀ i, (g i).Rep a (fun x => f x i)) :
    (Net.sum g).Rep a (fun x => ∑ i, f x i) :=
  (sum_list h (List.finRange d)).congr fun x => by rw [← List.ofFn_eq_map,List.sum_ofFn]

theorem le (hf : u.Rep a f) (hg : v.Rep a g) : (u.le v).Rep a (fun x => f x ≤ g x) := by
  intro x
  rw [Net.le,Expr.yes_weak,scalar.mp hf,scalar.mp hg]

theorem lt (hf : u.Rep a f) (hg : v.Rep a g) : (u.lt v).Rep a (fun x => f x < g x) := by
  intro x
  rw [Net.lt,Expr.yes_strict,scalar.mp hf,scalar.mp hg]

theorem eq (hf : u.Rep a f) (hg : v.Rep a g) : (u.eq v).Rep a (fun x => f x = g x) :=
  ((hf.le hg).and (hg.le hf)).congr fun _ => le_antisymm_iff.symm

theorem max (hf : u.Rep a f) (hg : v.Rep a g) :
    (u.max v).Rep a (fun x => Max.max (f x) (g x)) :=
  ((hf.le hg).cond hg hf).congr fun x => (max_def (f x) (g x)).symm

theorem abs (hf : u.Rep a f) : u.abs.Rep a (fun x => |f x|) :=
  (hf.max hf.neg).congr fun _ => abs_eq_max_neg.symm

theorem isTrue {v : Net A Bool} {b : X → Bool} (hb : v.Rep a b) :
    v.isTrue.Rep a (fun x => b x = true) := by
  intro x
  rw [Net.isTrue,Expr.yes,hb]
  change 1 ≤ (if b x then (1 : ℝ) else 0) ↔ b x = true
  cases b x <;> norm_num

theorem bool (a : X → A) (b : Bool) : (Net.bool A b).Rep a (fun _ => b) := by
  cases b <;> intro j x <;> rfl

end Rep
end Net

def Guard.decide (u : Guard A) : Net A Bool := u.cond (Net.bool A true) (Net.bool A false)

theorem Guard.Rep.decide {u : Guard A} {p : X → Prop} [DecidablePred p] (hp : u.Rep a p) :
    u.decide.Rep a (fun x => Decidable.decide (p x)) := by
  apply (hp.cond (Net.Rep.bool a true) (Net.Rep.bool a false)).congr
  intro x
  by_cases h : p x <;> simp [h]

end Lumii.Driver.Build
