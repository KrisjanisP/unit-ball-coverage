import Lumii.PlaneCut.Ram.Masks.Code

/-!
An environment contains the pivots of the active nested loops. Its
width depends on the fixed recipe, and its values come from the input.
An address map must itself be a family of numerical expressions.
-/

namespace Lumii.PlaneCut.Ram.Generator
noncomputable section
open Input Rewrite Pad Masks

structure Env where
  Dom : Type
  n : ℕ
  read : Dom → Fin n → ℝ

def Env.words (E : Env) (x : E.Dom) := (List.ofFn (E.read x)).reverse

theorem Env.length (E : Env) (x : E.Dom) : (E.words x).length = E.n := by
  rw [words,List.length_reverse,List.length_ofFn]

def nil : Env := ⟨Unit,0,fun _ => Fin.elim0⟩

def backward (k : Key) : Fin 3 → ℝ := ![k.2,k.1 1,k.1 0]

def push (E : Env) : Env :=
  ⟨E.Dom × Key,E.n+3,fun x => Fin.append (E.read x.1) (backward x.2)⟩

theorem push_words (E : Env) (x : E.Dom) (k : Key) :
    (push E).words (x,k) = List.ofFn (key3 k) ++ E.words x := by
  simp only [Env.words,push,List.ofFn_fin_append,List.reverse_append]
  rfl

def Scalar (E : Env) (f : E.Dom → ℝ) :=
  ∃ e : Expr E.n, ∀ x, e.val (E.read x) = f x

def Bit (E : Env) (f : E.Dom → Bool) := Scalar E (fun x => flag (f x))

def Map (D E : Env) (u : D.Dom → E.Dom) :=
  ∀ i, Scalar D (fun x => E.read (u x) i)

variable {B D E : Env} {v : B.Dom → D.Dom} {u : D.Dom → E.Dom}

theorem Map.id (E : Env) : Map E E id := fun i => ⟨.load i,fun _ => rfl⟩

theorem Scalar.reindex {f : E.Dom → ℝ} (h : Scalar E f) (hu : Map D E u) :
    Scalar D (fun x => f (u x)) := by
  obtain ⟨e,he⟩ := h
  unfold Map Scalar at hu
  choose g hg using hu
  refine ⟨e.plug g,fun x => ?_⟩
  rw [Expr.val_plug]
  exact (congrArg e.val (funext fun i => hg i x)).trans (he (u x))

theorem Map.comp (hu : Map D E u) (hv : Map B D v) :
    Map B E (fun x => u (v x)) := fun i => (hu i).reindex hv

theorem forget (E : Env) : Map (push E) E (fun x => x.1) := by
  intro i
  exact ⟨.load (Fin.castAdd 3 i), fun x => Fin.append_left ..⟩

def Tests (E : Env) (f : E.Dom → Key → Bool) :=
  ∃ e : Expr (E.n+3), ∀ x k, e.val (Fin.append (E.read x) (key3 k)) = flag (f x k)

def frame (E : Env) (x : E.Dom) (m l : ℕ) (s : List ℝ) :=
  (m:ℝ)::(l:ℝ)::(E.words x ++ s)

theorem frame_length (E : Env) (x : E.Dom) (m l : ℕ) (s : List ℝ) :
    (frame E x m l s).length = E.n+s.length+2 := by
  simp only [frame,List.length_cons,List.length_append,Env.length]

abbrev Rows (E : Env) := E.Dom → List Key → Halve.Masks

def Emits (E : Env) (f : Rows E) (p : Part) (c : ℕ) :=
  ∀ (x : E.Dom) (L : List Key) (n : ℕ), L.length = 2*n → 0 < n →
    ∀ (m : ℕ) (s T A S : List ℝ),
    let X := f x L
    let t := c*(X.length*(L.length+1))
    0 < X.length ∧
      p.Runs ⟨frame E x m L.length s,flatten key3 L ++ T,A,S⟩
        ⟨frame E x (m+X.length) L.length s,flatten key3 L ++ T,A,
          flatten (record L) X.reverse ++ S⟩
        t (t+E.n+s.length+T.length+A.length+S.length)

def Feasible (E : Env) (f : Rows E) := ∃ p c, Emits E f p c

theorem Feasible.congr {f g : Rows E} (h : Feasible E f) (he : ∀ x L, f x L = g x L) :
    Feasible E g := (show f = g from funext fun x => funext (he x)) ▸ h

theorem Emits.append {f g : Rows E} {p q : Part} {c d : ℕ}
    (hf : Emits E f p c) (hg : Emits E g q d) :
    Emits E (fun x L => f x L ++ g x L) (p.seq q) (c+d+4) := by
  intro x L n hl hn m s T A S
  let X := f x L
  let Y := g x L
  obtain ⟨ha,h₀⟩ := hf x L n hl hn m s T A S
  obtain ⟨hb,h₁⟩ := hg x L n hl hn (m+X.length) s T A (flatten (record L) X.reverse ++ S)
  have hr : flatten (record L) (X++Y).reverse ++ S =
      flatten (record L) Y.reverse ++ (flatten (record L) X.reverse ++ S) := by
    simp only [List.reverse_append,flatten,List.flatMap_append,List.append_assoc]
  dsimp only
  rw [List.length_append,hr,← Nat.add_assoc m]
  have hw : (f x L).length ≤ (f x L).length*(L.length+1) :=
    Nat.le_mul_of_pos_right _ (by omega)
  refine ⟨by omega,(h₀.join h₁).mono ?_ ?_⟩ <;>
    simp only [X,List.length_append,List.length_reverse,flatten_length,Nat.add_mul,Nat.mul_add,
      Nat.mul_one,max_le_iff] <;> omega

theorem Feasible.append {f g : Rows E} (hf : Feasible E f) (hg : Feasible E g) :
    Feasible E (fun x L => f x L ++ g x L) := by
  obtain ⟨p,c,hp⟩ := hf
  obtain ⟨q,d,hq⟩ := hg
  exact ⟨p.seq q,c+d+4,Emits.append hp hq⟩

end
end Lumii.PlaneCut.Ram.Generator
