import Lumii.PlaneCut.Ram.Part.Laps
import Lumii.PlaneCut.Ram.Part.Choose
import Lumii.PlaneCut.Ram.Compress.Half

/-!
The pending commands are on data. Tags 1, 2 and 3 stand for entry,
return from the first child, and return from the second. The zero tag
exits the entire merge. All arguments are word counts or key counts;
there is no inspection of keys to detect a run boundary.
-/

namespace Lumii.PlaneCut.Ram.Compress
noncomputable section
open Rewrite

def active : Rule Bool :=
  ⟨1,0,0,0,.test (.weak (.load 0) .zero) (.send false ⟨[],[],[],[]⟩)
    (.send true ⟨[.load 0],[],[],[]⟩)⟩

def root : Rule Bool :=
  ⟨1,0,0,0,.test (.weak (.load 0) .one) (.send true ⟨[],[],[],[]⟩)
    (.send false ⟨[.load 0],[],[],[]⟩)⟩

def first : Rule Bool :=
  ⟨1,0,0,0,.test (.weak (.load 0) (.add .one .one)) (.send true ⟨[],[],[],[]⟩)
    (.send false ⟨[],[],[],[]⟩)⟩

def enter : Rule Unit :=
  let n : Expr 2 := .load 1
  let b : Expr 2 := .load 0
  let m := n.div (.add .one .one)
  ⟨2,0,0,0,.test (n.weak b) (.send () ⟨[],[],[],[]⟩)
    (.send () ⟨[.one,m,b,.add .one .one,m,b],[],[],[]⟩)⟩

def control (p q : Part) := Part.loop active
  (Part.choose root (Part.line enter) (Part.choose first p q))
def header := active.size+root.size+first.size

def mark (i : ℝ) : Stacks := ⟨[i],[],[],[]⟩
def empty : Stacks := ⟨[],[],[],[]⟩

private theorem guard (i : ℝ) (hi : 0 < i) : active.eval (mark i) = (true,mark i) := by
  rw [Rule.eval,active,Tree.eval]
  split
  · rename_i h; exact (not_le.mpr hi ((Expr.yes_weak ..).mp h)).elim
  · rfl

private theorem call_eq : root.eval (mark 1) = (true,empty) := by
  rw [Rule.eval,root,Tree.eval]
  split
  · rfl
  · rename_i h; exact (h ((Expr.yes_weak ..).mpr le_rfl)).elim

private theorem ret_eq (i : ℝ) (hi : 1 < i) : root.eval (mark i) = (false,mark i) := by
  rw [Rule.eval,root,Tree.eval]
  split
  · rename_i h; exact (not_le.mpr hi ((Expr.yes_weak ..).mp h)).elim
  · rfl

private theorem park_eq : first.eval (mark (1+1)) = (true,empty) := by
  rw [Rule.eval,first,Tree.eval]
  split
  · rfl
  · rename_i h; exact (h ((Expr.yes_weak ..).mpr le_rfl)).elim

private theorem halve_eq : first.eval (mark (1+1+1)) = (false,empty) := by
  rw [Rule.eval,first,Tree.eval]
  split
  · rename_i h
    have ht : (1:ℝ)+1+1 ≤ 1+1 := (Expr.yes_weak ..).mp h
    norm_num at ht
  · rfl

variable {p q : Part} {x y : Stacks} {t w : ℕ}

theorem control_exit (p q : Part) (x : Stacks) :
    (control p q).Runs ((mark 0).join x) x active.size (21+x.size+active.size) := by
  have he : active.eval (mark 0) = (false,empty) := by
    rw [Rule.eval,active,Tree.eval]
    split
    · rfl
    · rename_i h; exact (h ((Expr.yes_weak ..).mpr le_rfl)).elim
  have h := Part.stop (Part.choose root (Part.line enter) (Part.choose first p q))
    x ⟨rfl,rfl,rfl,rfl⟩ he
  refine h.mono le_rfl ?_
  rw [Quad.join_size,show (mark 0).size = 1 from rfl]; omega

theorem control_entry (p q : Part) (h : (Part.line enter).Runs x y t w) :
    (control p q).Laps ((mark 1).join x) y (header+t) (max (21+x.size+header) w) := by
  have hb := Part.choose_run (p := Part.line enter) (q := Part.choose first p q) (s := x)
    ⟨rfl,rfl,rfl,rfl⟩ call_eq h
  have ha := Part.lap (s := x) ⟨rfl,rfl,rfl,rfl⟩ (guard 1 (by norm_num)) hb
  refine ha.mono (by unfold header; omega) ?_
  rw [Quad.join_size,show (mark 1).size = 1 from rfl]; unfold header; omega

private theorem control_return {i : ℝ} {flag : Bool} (hi : 1 < i)
    (hf : first.eval (mark i) = (flag,empty)) (h : (if flag then p else q).Runs x y t w) :
    (control p q).Laps ((mark i).join x) y (header+t) (max (21+x.size+header) w) := by
  have hb := Part.choose_run (p := p) (q := q) (s := x) ⟨rfl,rfl,rfl,rfl⟩ hf h
  have hr := Part.choose_run (p := Part.line enter) (q := Part.choose first p q)
    (s := x) ⟨rfl,rfl,rfl,rfl⟩ (ret_eq i hi) hb
  have ha := Part.lap (s := x) ⟨rfl,rfl,rfl,rfl⟩ (guard i (by linarith)) hr
  refine ha.mono (by unfold header; omega) ?_
  rw [Quad.join_size,show (mark i).size = 1 from rfl]; unfold header; omega

theorem control_park (q : Part) (h : p.Runs x y t w) :
    (control p q).Laps ((mark (1+1)).join x) y (header+t) (max (21+x.size+header) w) :=
  control_return (by norm_num) park_eq h

theorem control_halve (p : Part) (h : q.Runs x y t w) :
    (control p q).Laps ((mark (1+1+1)).join x) y (header+t) (max (21+x.size+header) w) :=
  control_return (by norm_num) halve_eq h

end
end Lumii.PlaneCut.Ram.Compress
