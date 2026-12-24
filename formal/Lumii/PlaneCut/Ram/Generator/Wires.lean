import Lumii.PlaneCut.Ram.Generator.Env
import Lumii.PlaneCut.Ram.Masks.Pair

/-!
The active pair sits on tape 1. Its six coordinates precede the
environment in the gather order. The same compiled gate is plugged
into two sets of wires, one for each slot.
-/

namespace Lumii.PlaneCut.Ram.Generator
noncomputable section
open Input Rewrite Pad Masks

namespace Pins
variable {n : ℕ}

def vector (a : Fin 6 → ℝ) (b : Fin n → ℝ) (c : Fin 7 → ℝ) : Fin (n+13) → ℝ :=
  fun i => Fin.append a (Fin.append b c) (i.cast (by omega))

def front (i : Fin 6) : Expr (n+13) := .load ((i.castAdd (n+7)).cast (by omega))
def middle (i : Fin n) : Expr (n+13) :=
  .load ((Fin.natAdd 6 (i.castAdd 7)).cast (by omega))
def back (i : Fin 7) : Expr (n+13) :=
  .load ((Fin.natAdd 6 (Fin.natAdd n i)).cast (by omega))

variable (a : Fin 6 → ℝ) (b : Fin n → ℝ) (c : Fin 7 → ℝ)

theorem front_val (i : Fin 6) : (front i).val (vector a b c) = a i := by
  simp only [front,Expr.val,vector,Fin.cast_cast,Fin.cast_eq_self,Fin.append_left]

theorem middle_val (i : Fin n) : (middle i).val (vector a b c) = b i := by
  simp only [middle,Expr.val,vector,Fin.cast_cast,Fin.cast_eq_self,Fin.append_right,Fin.append_left]

theorem back_val (i : Fin 7) : (back i).val (vector a b c) = c i := by
  simp only [back,Expr.val,vector,Fin.cast_cast,Fin.cast_eq_self,Fin.append_right]

theorem middle_map :
    (List.ofFn (middle (n := n))).reverse.map (fun e => e.val (vector a b c)) =
      (List.ofFn b).reverse := by
  rw [List.map_reverse,List.map_ofFn]
  exact congrArg List.reverse (congrArg List.ofFn (funext fun i => middle_val a b c i))

def wires (q : Fin 3 → Fin 6) := Fin.append (middle (n := n)) (fun i => front (q i))

theorem plug (e : Expr (n+3)) (q : Fin 3 → Fin 6) (k : Key)
    (h : ∀ i, a (q i) = key3 k i) :
    (e.plug (wires q)).val (vector a b c) = e.val (Fin.append b (key3 k)) := by
  rw [Expr.val_plug]
  apply congrArg e.val
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [wires,Fin.append_left,middle_val]
  · simp only [wires,Fin.append_right,front_val,h]

def pair (x y : Key) : Fin 6 → ℝ := Fin.append (backward y) (backward x)

def info (i m l : ℕ) (v : Fin 4 → ℝ) : Fin 7 → ℝ := ![(l:ℝ),m,v 3,v 2,v 1,v 0,i]

def input (E : Env) (z : E.Dom) (i m l : ℕ) (v : Fin 4 → ℝ) (x y : Key) : Stacks :=
  ⟨(i:ℝ)::(List.ofFn v ++ frame E z m l []),[],flatten key3 [x,y],[]⟩

theorem inputs (E : Env) (z : E.Dom) (i m l : ℕ) (v : Fin 4 → ℝ) (x y : Key) :
    (input E z i m l v x y).inputs (E.n+13) = vector (pair x y) (E.read z) (info i m l v) := by
  apply List.ofFn_injective
  have hl : (input E z i m l v x y).size = E.n+13 := by
    simp only [Quad.size,input,List.length_cons,List.length_append,frame_length,List.length_nil,
      List.length_ofFn,flatten_length]
    omega
  unfold vector
  rw [Quad.inputs_eq _ hl,← List.ofFn_congr (show 6+(E.n+7) = E.n+13 by omega),
    List.ofFn_fin_append,List.ofFn_fin_append]
  simp only [input,Quad.collect,frame,List.append_nil,List.reverse_nil,List.nil_append,
    List.reverse_cons,List.reverse_append,Env.words,List.reverse_reverse,List.append_assoc]
  rfl

end Pins

open Pins

def applyPair {n : ℕ} (e : Expr (n+3)) : Rule Unit :=
  let a := e.plug (wires ![5,4,3])
  let b := e.plug (wires ![2,1,0])
  let d := a.sub b
  let two : Expr (n+13) := .add .one .one
  let u := (a.add ((b.add (back 5)).div two)).div two
  let v := ((Expr.one.add d).add (back 4)).div (two.mul two)
  let w := (back 3).add (d.mul d)
  ⟨n+7,0,6,0,.send () ⟨[back 6,u,v,w,.zero,back 1,back 0] ++ (List.ofFn middle).reverse,
    [front 5,front 4,front 3,front 2,front 1,front 0],[],[]⟩⟩

variable {E : Env} {f : E.Dom → Key → Bool} {e : Expr (E.n+3)}

theorem applyPair_eval (he : ∀ z k, e.val (Fin.append (E.read z) (key3 k)) = flag (f z k))
    (z : E.Dom) (i m l : ℕ) (R : Halve.Pairs) (x y : Key) :
    (applyPair e).eval (input E z i m l (partialRow (f z) R) x y) =
      ((),⟨(i:ℝ)::(List.ofFn (partialRow (f z) ((x,y)::R)) ++ frame E z m l []),
        flatten key3 [x,y],[],[]⟩) := by
  let v := partialRow (f z) R
  let a := pair x y
  let b := E.read z
  let c := info i m l v
  let r := vector a b c
  have hx : (e.plug (wires ![5,4,3])).val r = flag (f z x) :=
    (plug a b c e _ x (by intro j; fin_cases j <;> rfl)).trans (he z x)
  have hy : (e.plug (wires ![2,1,0])).val r = flag (f z y) :=
    (plug a b c e _ y (by intro j; fin_cases j <;> rfl)).trans (he z y)
  have hi : (input E z i m l (partialRow (f z) R) x y).inputs (E.n+7+0+6+0) = r := inputs ..
  simp only [applyPair,Rule.eval,Tree.eval,hi,Quad.map,List.map_append,List.map_cons,List.map_nil,
    partial_cons]
  simp only [r] at hx hy ⊢
  simp only [middle_map,Expr.val,hx,hy,back_val,front_val,one_add_one_eq_two,
    show (2:ℝ)*2 = 4 by norm_num]
  simp only [frame,List.append_nil]
  rfl

theorem applyPair_run (he : ∀ z k, e.val (Fin.append (E.read z) (key3 k)) = flag (f z k))
    (z : E.Dom) (i m l : ℕ) (R : Halve.Pairs) (x y : Key) (s T A S : List ℝ) :
    let d := frame E z m l s
    (Part.line (applyPair e)).Runs
      ⟨(i:ℝ)::(List.ofFn (partialRow (f z) R) ++ d),T,flatten key3 [x,y] ++ A,S⟩
      ⟨(i:ℝ)::(List.ofFn (partialRow (f z) ((x,y)::R)) ++ d),flatten key3 [x,y] ++ T,A,S⟩
      (Part.line (applyPair e)).size
      (33+E.n+s.length+T.length+A.length+S.length+(Part.line (applyPair e)).size) := by
  have ha := Part.line_run (applyPair e) _ _ ⟨s,T,A,S⟩
    ⟨by simp only [input,List.length_cons,List.length_append,List.length_ofFn,frame_length,
          List.length_nil,applyPair]; omega,rfl,rfl,rfl⟩ (applyPair_eval he z i m l R x y)
  rw [Quad.join_size] at ha
  simp only [Quad.join,input,frame,List.append_nil,List.nil_append,List.cons_append,
    List.append_assoc] at ha
  refine ha.mono le_rfl ?_
  simp only [Quad.size,Env.length,List.length_cons,List.length_append,List.length_ofFn,
    flatten_length,List.length_nil]; omega

end
end Lumii.PlaneCut.Ram.Generator
