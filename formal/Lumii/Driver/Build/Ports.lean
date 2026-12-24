import Lumii.Driver.Ports
import Lumii.Driver.Build.Net

/-! Compile a specified net to one prefix rule, preserving all four stack tails. -/

open Lumii.PlaneCut.Ram Lumii.PlaneCut.Ram.Rewrite
namespace Lumii.Driver.Build

variable {X A B C D E F G H : Type}
  [Pack A] [Pack B] [Pack C] [Pack D] [Pack E] [Pack F] [Pack G] [Pack H]

namespace Net

/-- In `Quad.collect` the blocks are D, C, A, B, with only B in forward order. -/
private def loads (a b c d : ℕ) : Fin (a + (b + (c + d))) → Expr (a+b+c+d) :=
  Fin.append (fun j : Fin a => .load ⟨d + (c + j.rev.val),by omega⟩)
    (Fin.append (fun j : Fin b => .load ⟨d + (c + (a + j.val)),by omega⟩)
      (Fin.append (fun j : Fin c => .load ⟨d + j.rev.val,by omega⟩)
        (fun j : Fin d => .load ⟨j.rev.val,by omega⟩)))

private theorem after_block (x : A) (ys : List ℝ) (i : ℕ) :
    ((words x).reverse ++ ys)[width A + i]? = ys[i]? := by
  rw [List.getElem?_append_right (by simp),List.length_reverse,words_length,
    Nat.add_sub_cancel_left]

private theorem in_block (x : A) (ys : List ℝ) (j : Fin (width A)) :
    ((words x).reverse ++ ys)[j.rev.val]? = some (fields x j) := by
  have hj : j.rev.val < (words x).length := by rw [words_length]; exact j.rev.isLt
  rw [List.getElem?_append_left (by rw [List.length_reverse]; exact hj),
    List.getElem?_reverse hj,words_length,
    show width A - 1 - j.rev.val = j.val by rw [Fin.val_rev]; omega]
  simp [words]

private theorem val_loads (a : A) (b : B) (c : C) (d : D) :
    (fun j => (loads (width A) (width B) (width C) (width D) j).val
      ((ports a b c d).inputs _)) = fields (a,b,c,d) := by
  change _ = Fin.append (fields a) (Fin.append (fields b) (Fin.append (fields c) (fields d)))
  funext j
  refine Fin.addCases (fun i => ?_) (Fin.addCases (fun i => ?_)
    (Fin.addCases (fun i => ?_) (fun i => ?_))) j <;>
    simp only [loads,Fin.append_left,Fin.append_right,Expr.val,Quad.inputs,ports,Quad.collect,
      after_block,in_block,Option.getD_some]
  simp [words]

private def outputs (v : Net (A × B × C × D) E) :=
  List.ofFn fun j => (v.code j).plug (loads (width A) (width B) (width C) (width D))

def portsRule (u : Net (A × B × C × D) (E × F × G × H)) : Rule Unit :=
  ⟨width A,width B,width C,width D,.send ()
    ⟨outputs u.fst,outputs u.snd.fst,outputs u.snd.snd.fst,outputs u.snd.snd.snd⟩⟩

def part (u : Net (A × B × C × D) (E × F × G × H)) : Part := Part.line u.portsRule

namespace Rep

variable {a : X → A} {b : X → B} {c : X → C} {d : X → D}
  {e : X → E} {f : X → F} {g : X → G} {h : X → H}
  {u : Net (A × B × C × D) (E × F × G × H)}

private theorem outputs_eval {v : Net (A × B × C × D) E}
    (hv : v.Rep (fun x => (a x,b x,c x,d x)) e) (x : X) :
    (outputs v).map (fun r => r.val ((ports (a x) (b x) (c x) (d x)).inputs _)) =
      words (e x) := by
  rw [outputs,List.map_ofFn,words]
  apply congrArg List.ofFn
  funext j
  rw [Function.comp_apply,Expr.val_plug,val_loads]
  exact hv j x

theorem ports_rule
    (hu : u.Rep (fun x => (a x,b x,c x,d x)) (fun x => (e x,f x,g x,h x))) :
    (∀ x, u.portsRule.matchesInput (ports (a x) (b x) (c x) (d x))) ∧
    (∀ x, u.portsRule.eval (ports (a x) (b x) (c x) (d x)) =
      ((),ports (e x) (f x) (g x) (h x))) := by
  constructor
  · intro x
    exact ⟨words_length _,words_length _,words_length _,words_length _⟩
  · intro x
    simp only [portsRule,Rule.eval,Tree.eval,Quad.map,ports]
    congr 2
    · exact hu.fst.outputs_eval x
    · exact hu.snd.fst.outputs_eval x
    · exact hu.snd.snd.fst.outputs_eval x
    · exact hu.snd.snd.snd.outputs_eval x

theorem ports_run
    (hu : u.Rep (fun x => (a x,b x,c x,d x)) (fun x => (e x,f x,g x,h x))) :
    ∀ x s, u.part.Runs ((ports (a x) (b x) (c x) (d x)).join s)
      ((ports (e x) (f x) (g x) (h x)).join s) u.part.size
      (20 + ((ports (a x) (b x) (c x) (d x)).join s).size + u.part.size) := by
  obtain ⟨hm,he⟩ := hu.ports_rule
  exact fun x s => Part.line_run u.portsRule _ _ s (hm x) (he x)

end Rep
end Net
end Lumii.Driver.Build
