import Lumii.Driver.Build.Ports
import Lumii.Driver.Build.Arithmetic
import Lumii.PlaneCut.Ram.Part.Choose

/-!
Local cost accounting for the peel passes. Charge enough for both the
running time and the increase in live words. The protected tails then
occur just once in a sequence of passes, even if a pass copies rows.
-/

open Lumii.Driver Lumii.Driver.Build Lumii.PlaneCut.Ram Lumii.PlaneCut.Ram.Rewrite

namespace Lumii.Localize.Peel

structure Step (p : Part) (x y : Stacks) (t : ℕ) : Prop where
  run : p.Runs x y t (20 + x.size + t)
  grow : y.size ≤ x.size + t

variable {p q : Part} {x y z : Stacks} {t u : ℕ}

theorem Step.mono (h : Step p x y t) (ht : t ≤ u) : Step p x y u :=
  ⟨h.run.mono ht (by omega), le_trans h.grow (by omega)⟩

theorem Step.seq (h : Step p x y t) (k : Step q y z u) : Step (p.seq q) x z (t + u) := by
  have := h.grow
  exact ⟨(h.run.join k.run).mono le_rfl (by omega), le_trans k.grow (by omega)⟩

variable {X A B C D E F G H : Type}
  [Pack A] [Pack B] [Pack C] [Pack D] [Pack E] [Pack F] [Pack G] [Pack H]

def cost (v : Net (A × B × C × D) (E × F × G × H)) :=
  v.part.size + (width E + width F + width G + width H)

theorem ports_step {a : X → A} {b : X → B} {c : X → C} {d : X → D}
    {e : X → E} {f : X → F} {g : X → G} {h : X → H}
    {v : Net (A × B × C × D) (E × F × G × H)}
    (hv : v.Rep (fun i => (a i,b i,c i,d i)) (fun i => (e i,f i,g i,h i)))
    (i : X) (s : Stacks) :
    Step v.part ((ports (a i) (b i) (c i) (d i)).join s)
      ((ports (e i) (f i) (g i) (h i)).join s) (cost v) := by
  refine ⟨(hv.ports_run i s).mono ?_ ?_, ?_⟩ <;>
    simp only [cost,Quad.join_size,ports_size] <;> omega

theorem zero (p : Part) (x : Stacks) :
    Step p.times (Part.counted 0 x) x Part.countGate.size := by
  refine ⟨(Part.zero_times p x).mono le_rfl ?_, ?_⟩ <;>
    rw [Part.counted_size] <;> omega

/-- Unlike `Part.succ_times`, permit the body to stop the loop early. -/
theorem more (n : ℕ) (h : Step p (Part.counted n x) y t) (k : Step p.times y z u) :
    Step p.times (Part.counted (n+1) x) z (Part.countGate.size + t + u) := by
  let r := ((n+1:ℕ):ℝ)
  have hp : ¬ r ≤ 0 := not_le.mpr (by unfold r; positivity)
  have he : Part.countGate.eval ⟨[r],[],[],[]⟩ = (true,⟨[(n:ℝ)],[],[],[]⟩) := by
    rw [Rule.eval,Part.countGate,Tree.eval]
    split
    · rename_i h; exact (hp ((Expr.yes_weak ..).mp h)).elim
    · change (true, (⟨[r-1],[],[],[]⟩ : Stacks)) = _
      simp [r]
  have run := Part.next (s := x) ⟨rfl,rfl,rfl,rfl⟩ he h.run k.run
  have hg := h.grow
  have kg := k.grow
  have hs : (Quad.join (⟨[r],[],[],[]⟩ : Stacks) x).size = x.size+1 :=
    Part.counted_size (n+1) x
  rw [Part.counted_size] at hg
  refine ⟨run.mono le_rfl ?_, ?_⟩ <;> simp only [Part.counted_size,hs,max_le_iff] <;> omega

private def flagGate : Rule Bool :=
  ⟨1,0,0,0,.test (.weak .one (.load 0)) (.send true ⟨[],[],[],[]⟩)
    (.send false ⟨[],[],[],[]⟩)⟩

private theorem flag_eval (f : Bool) :
    flagGate.eval (ports f () () ()) = (f,ports () () () ()) := by
  have he : (Expr.weak .one (.load (0 : Fin 1))).yes ((ports f () () ()).inputs 1) ↔
      f = true := by
    rw [Expr.yes_weak]
    change (1:ℝ) ≤ (if f then 1 else 0) ↔ f = true
    cases f <;> simp
  rw [flagGate,Rule.eval,Tree.eval]
  split
  · rename_i h
    cases he.mp h
    rfl
  · rename_i h
    cases f
    · rfl
    · exact (h (he.mpr rfl)).elim

def branch (p q : Part) := Part.choose flagGate p q
def flagCost := flagGate.size

theorem choose (p q : Part) (f : Bool) (h : Step (if f then p else q) x y t) :
    Step (branch p q) ((ports f () () ()).join x) y (flagCost+t) := by
  refine ⟨(Part.choose_run (p := p) (q := q) (s := x) ⟨rfl,rfl,rfl,rfl⟩
    (flag_eval f) h.run).mono le_rfl ?_, le_trans h.grow ?_⟩ <;>
    rw [Quad.join_size,flagCost] <;> omega

end Lumii.Localize.Peel
