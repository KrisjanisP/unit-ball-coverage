import Lumii.PlaneCut.Ram.Generator.Env
import Lumii.PlaneCut.Ram.Masks.Unique
import Lumii.PlaneCut.Ram.Halve

/-!
The abstract table charge pays for a full scan for each raw mask,
including the discarded duplicates. Only the membership-search charge
pays for the visits made during duplicate removal.
-/

namespace Lumii.PlaneCut.Ram.Generator
noncomputable section
open scoped Classical
open Input Rewrite Pad Masks

theorem material_floor (a : Trace.Recipe .direct Key) (L : List Key) :
    (a.rows L).length*(L.length+1) ≤ a.material L := by
  have h := List.sum_le_sum (l := a.build L)
    (f := fun _ => L.length+1) (g := fun g => 1+L.length*(g.ticks+1))
    (by intro g _; rw [Nat.mul_succ]; omega)
  rw [List.map_const',List.sum_replicate,smul_eq_mul] at h
  rw [Trace.Recipe.rows,List.length_map,Trace.Recipe.material]
  exact h.trans (Nat.le_add_left _ _)

def zeroCount : Rule Unit := ⟨0,0,0,0,.send () ⟨[.zero],[],[],[]⟩⟩

def tables (p : Part) := ((Part.line zeroCount).seq p).seq normalize
def multiplier (c : ℕ) := (Part.line zeroCount).size+c+normalize.size+40

private theorem bounds (a b k n c : ℕ) (h : n*(k+1) ≤ a) :
    let z := (Part.line zeroCount).size
    let r := normalize.size
    let t := multiplier c*(a+n+b+k+1)
    z+c*(n*(k+1))+r*(n+b+1) ≤ t ∧
      max (21+3*k+z) (max (c*(n*(k+1))) (32+8*n+3*k+r)) ≤ t := by
  let t := a+n+b+k+1
  have ha := Nat.mul_le_mul_left c (show n*(k+1) ≤ t by unfold t; omega)
  have hb := Nat.mul_le_mul_left normalize.size (show n+b+1 ≤ t by unfold t; omega)
  have hz := Nat.le_mul_of_pos_right (Part.line zeroCount).size (show 0 < t by unfold t; omega)
  have hr := Nat.le_mul_of_pos_right normalize.size (show 0 < t by unfold t; omega)
  unfold t at *
  simp only [multiplier,Nat.add_mul,max_le_iff]; omega

theorem tables_run (a b : Trace.Recipe .direct Key) {p : Part} {c : ℕ}
    (hp : Emits nil (fun _ L => a.rows L ++ b.rows L) p c)
    (L : List Key) (n : ℕ) (hl : L.length = 2*n) (hn : 0 < n) (s T A S : List ℝ) :
    let t := a.mergeRows b L
    let u := multiplier c*(t.2+L.length+1)
    (tables p).Runs ⟨(L.length:ℝ)::s,flatten key3 L ++ T,A,S⟩
      (Halve.initial L t.1 s T A S) u (u+s.length+T.length+A.length+S.length) := by
  let X := a.rows L ++ b.rows L
  have hx : rowsOK L X := fun x h =>
    (List.mem_append.mp h).elim (a.rows_normal L x) (b.rows_normal L x)
  have hf : X.length*(L.length+1) ≤ a.material L+b.material L := by
    rw [show X.length = _ from List.length_append,Nat.add_mul]
    exact Nat.add_le_add (material_floor ..) (material_floor ..)
  have h₀ := Part.line_run zeroCount ⟨[],[],[],[]⟩ ⟨[0],[],[],[]⟩
    ⟨(L.length:ℝ)::s,flatten key3 L ++ T,A,S⟩ ⟨rfl,rfl,rfl,rfl⟩ rfl
  have h₁ := (hp () L n hl hn 0 s T A S).2
  have h₂ := normalize_run L X hx s (flatten key3 L ++ T) A S
  have he : nil.words () = [] := rfl
  simp only [frame,he,List.nil_append,Nat.cast_zero,Nat.zero_add,show nil.n = 0 from rfl,
    Nat.add_zero] at h₁
  have ht : (a.mergeRows b L).2 = a.material L+b.material L+X.length+(Trace.unique X).2 := by
    rw [Trace.Recipe.mergeRows]; simp only [X,List.length_append,Nat.add_assoc]
  obtain ⟨hu,hw⟩ := bounds _ (Trace.unique X).2 _ _ c hf
  dsimp only
  rw [ht]
  refine ((h₀.join h₁).join h₂).mono hu ?_
  simp only [Quad.join,Quad.size,List.length_append,List.length_cons,List.length_nil,
    flatten_length,max_le_iff]
  rw [← show X.length = (a.rows L).length+(b.rows L).length from List.length_append]
  omega

theorem finish_eq {Q R : Type} {P : Trace.Test Key Q} {U : Trace.Test Key R}
    (D : Trace.Patterns P) (B : Trace.Patterns U) (L : List Key) :
    (D.machine B).finish L = D.recipe.mergeRows B.recipe L := by
  have h (a b : DecidableEq Key) :
      @Trace.Recipe.mergeRows Key _ .direct a = @Trace.Recipe.mergeRows Key _ .direct b := by
    rw [Subsingleton.elim a b]
  simp only [Trace.Patterns.machine,Trace.Patterns.table]
  rw [h _ (inferInstance : DecidableEq Key)]

theorem builds {p : Part} {c : ℕ}
    (hp : Emits nil (fun _ L =>
      Trace.cellMasks.recipe.rows L ++ Trace.pairMasks.recipe.rows L) p c) :
    Halve.BuildsRows (tables p) (multiplier c) := by
  intro L n hl hn _ s T A S
  have he : Trace.engine.finish L =
      Trace.cellMasks.recipe.mergeRows Trace.pairMasks.recipe L :=
    finish_eq Trace.cellMasks Trace.pairMasks L
  dsimp only
  rw [he]
  exact tables_run _ _ hp L n hl hn s T A S

end
end Lumii.PlaneCut.Ram.Generator
