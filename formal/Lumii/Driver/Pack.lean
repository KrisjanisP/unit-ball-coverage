import Lumii.PlaneCut.Ram.Generator.Env
import Lumii.Reduction.Rim

/-!
Fixed-width scalar records and compilable transformations on them.
The auxiliary domain `X` indexes all allowed inputs, of all lengths.
Only the designated fields of the input record can be read by a circuit.
-/

open Lumii.PlaneCut Lumii.PlaneCut.Ram Lumii.Reduction

namespace Lumii.Driver
noncomputable section

class Pack (A : Type) where
  width : ℕ
  fields : A → Fin width → ℝ

export Pack (width fields)

variable {X Y A B C D : Type} [Pack A] [Pack B] [Pack C] [Pack D]

def words (x : A) := List.ofFn (fields x)
def rows (L : List A) := L.flatMap words

@[simp] theorem words_length (a : A) : (words a).length = width A := List.length_ofFn

@[simp] theorem rows_length (L : List A) : (rows L).length = width A * L.length := by
  induction L with
  | nil => simp [rows]
  | cons a t ih => rw [show rows (a::t) = words a ++ rows t from rfl, List.length_append,
      words_length, ih, List.length_cons, Nat.mul_succ, Nat.add_comm]

instance : Pack Unit := ⟨0,fun _ => Fin.elim0⟩
instance : Pack ℝ := ⟨1,fun t _ => t⟩
instance : Pack Bool := ⟨1,fun t _ => if t then 1 else 0⟩
instance {d : ℕ} : Pack (Vec d) := ⟨d,fun v => v.ofLp⟩
instance : Pack Input.Row := ⟨5, rowWords⟩
instance : Pack (A × B) :=
  ⟨width A + width B,fun a => Fin.append (fields a.1) (fields a.2)⟩

@[simp] theorem words_prod (a : A) (b : B) : words (a,b) = words a ++ words b :=
  List.ofFn_fin_append _ _
@[simp] theorem words_unit : words () = [] := rfl
@[simp] theorem words_real (t : ℝ) : words t = [t] := rfl
@[simp] theorem words_bool (b : Bool) : words b = [if b then 1 else 0] := rfl
@[simp] theorem words_vec {d : ℕ} (a : Vec d) : words a = List.ofFn a.ofLp := rfl
@[simp] theorem width_prod : width (A × B) = width A + width B := rfl
@[simp] theorem width_unit : width Unit = 0 := rfl
@[simp] theorem width_real : width ℝ = 1 := rfl
@[simp] theorem width_bool : width Bool = 1 := rfl
@[simp] theorem width_vec (d : ℕ) : width (Vec d) = d := rfl

def Circuit (a : X → A) (b : X → B) : Prop :=
  ∀ j, ∃ e : Expr (width A), ∀ x, e.val (fields (a x)) = fields (b x) j

namespace Circuit

variable {a : X → A} {b : X → B} {c : X → C} {d : X → D}

theorem refl (a : X → A) : Circuit a a := fun j => ⟨.load j,fun _ => rfl⟩

theorem trans (h : Circuit a b) (g : Circuit b c) : Circuit a c := by
  intro j
  choose f hf using h
  obtain ⟨e,he⟩ := g j
  refine ⟨e.plug f,fun x => ?_⟩
  rw [Expr.val_plug]
  exact (congrArg e.val (funext fun i => hf i x)).trans (he x)

theorem pull (h : Circuit a b) (f : Y → X) : Circuit (fun x => a (f x)) (fun x => b (f x)) := by
  intro j
  obtain ⟨e,he⟩ := h j
  exact ⟨e,fun x => he (f x)⟩

theorem congr (h : Circuit a b) {g : X → B} (he : ∀ x, b x = g x) : Circuit a g :=
  funext he ▸ h

theorem pair (h : Circuit a b) (g : Circuit a c) : Circuit a (fun x => (b x,c x)) := by
  intro j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) (show Fin (width B + width C) from j)
  · obtain ⟨e,he⟩ := h i
    exact ⟨e,fun x => (he x).trans (Fin.append_left ..).symm⟩
  · obtain ⟨e,he⟩ := g i
    exact ⟨e,fun x => (he x).trans (Fin.append_right ..).symm⟩

theorem fst {p : X → B × C} (h : Circuit a p) : Circuit a (fun x => (p x).1) := by
  apply h.trans
  intro j
  exact ⟨.load (Fin.castAdd (width C) j),fun _ => Fin.append_left ..⟩

theorem snd {p : X → B × C} (h : Circuit a p) : Circuit a (fun x => (p x).2) := by
  apply h.trans
  intro j
  exact ⟨.load (Fin.natAdd (width B) j),fun _ => Fin.append_right ..⟩

theorem unit (a : X → A) : Circuit a (fun _ => ()) := fun j => Fin.elim0 j

theorem scalar {f : X → ℝ} : Circuit a f ↔
    ∃ e : Expr (width A), ∀ x, e.val (fields (a x)) = f x :=
  ⟨fun h => h ⟨0, by simp⟩,fun h _ => h⟩

theorem flag {f : X → Bool} : Circuit a f ↔ Circuit a (fun x => if f x then (1:ℝ) else 0) :=
  ⟨fun h => scalar.mpr (h ⟨0,by simp⟩),fun h _ => scalar.mp h⟩

theorem vec {k : ℕ} {v : X → Vec k} : Circuit a v ↔ ∀ i, Circuit a (fun x => v x i) :=
  ⟨fun h i => scalar.mpr (h i),fun h i => scalar.mp (h i)⟩

end Circuit

end
end Lumii.Driver
