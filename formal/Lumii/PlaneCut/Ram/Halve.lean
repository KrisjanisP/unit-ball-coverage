import Lumii.PlaneCut.Ram.Halve.Prepared
import Lumii.PlaneCut.Ram.Compress.Half
import Lumii.PlaneCut.Trace.Engine

/-!
Use the table charge only once. The geometric engine pays for the raw
rows before deduplication, so the number of surviving rows is covered.
The only input to the whole halving segment is the list of triples.
-/

namespace Lumii.PlaneCut.Ram.Halve
noncomputable section
open scoped Classical
open Input Rewrite Reduce Reduce.Table Pad

def BuildsRows (p : Part) (c : ℕ) :=
  ∀ (L : List Key) (n : ℕ), L.length = 2*n → 0 < n → Trace.catalogue.limit ≤ n →
    ∀ (s T A S : List ℝ),
    let t := Trace.engine.finish L
    let b := c*(t.2+L.length+1)
    p.Runs ⟨(L.length:ℝ)::s,flatten key3 L ++ T,A,S⟩ (initial L t.1 s T A S)
      b (b+s.length+T.length+A.length+S.length)

section
variable {K Q R : Type} [Trace.Channels K] {P : Trace.Test K Q} {U : Trace.Test K R}
  (D : Trace.Patterns P) (B : Trace.Patterns U)

theorem table_count (L : List K) :
    ((D.machine B).finish L).1.length ≤ ((D.machine B).finish L).2 := by
  have ht := (List.dedup_sublist (D.recipe.rows L ++ B.recipe.rows L)).length_le
  rw [List.length_append] at ht
  simp only [Trace.Patterns.machine,Trace.Patterns.table]
  rw [(D.recipe.mergeRows_spec B.recipe L).1]
  simp only [Trace.Recipe.mergeRows]
  omega

theorem half_eq [DecidableEq K] (L : List K) :
    let t := (D.machine B).finish L
    let u := loopCounted L.length t.1 (adjacent L) []
    (D.machine B).half L = (u.1,t.2+u.2+4*(1+L.length)) := by
  have he (a b : DecidableEq K) : @loopCounted K a = @loopCounted K b := by
    rw [Subsingleton.elim a b]
  simp only [Trace.Patterns.machine,Trace.Patterns.halveRows]
  rw [he _ (inferInstance : DecidableEq K)]

end

def part (p : Part) := p.seq prepared
def factor (c : ℕ) := c+prepared.size+64

private theorem bounds (m n a b c e : ℕ) (hm : m ≤ a) :
    let u := a+b+4*(1+2*n)
    c*(a+2*n+1)+e*(b+m+n+1) ≤ (c+e+64)*u ∧
      max (c*(a+2*n+1)) (56+7*m+6*n+e) ≤ (c+e+64)*u := by
  let u := a+b+4*(1+2*n)
  have hc := Nat.mul_le_mul_left c (show a+2*n+1 ≤ u by unfold u; omega)
  have he := Nat.mul_le_mul_left e (show b+m+n+1 ≤ u by unfold u; omega)
  have hp := Nat.le_mul_of_pos_right e (show 0 < u by unfold u; omega)
  dsimp only
  rw [Nat.add_mul (c+e),Nat.add_mul c]
  unfold u at *
  omega

theorem BuildsRows.halves {p : Part} {c : ℕ} (h : BuildsRows p c) :
    Compress.Halves Trace.engine (part p) (factor c) := by
  intro L n hl hn hu s T A S
  let t := Trace.engine.finish L
  let u := loopCounted L.length t.1 (adjacent L) []
  have ha := h L n hl hn hu s T A S
  have hb := prepared_run L n hl t.1 s T A S
  obtain ⟨ht,hw⟩ := bounds t.1.length n t.2 u.2 c prepared.size
    (table_count Trace.cellMasks Trace.pairMasks L)
  dsimp only
  have he : Trace.engine.half L = (u.1,t.2+u.2+4*(1+L.length)) :=
    half_eq Trace.cellMasks Trace.pairMasks L
  rw [he]
  refine (ha.join hb).mono ?_ ?_
  · change c*(t.2+L.length+1)+prepared.size*(u.2+t.1.length+n+1) ≤
      factor c*(t.2+u.2+4*(1+L.length))
    rw [hl]; exact ht
  · change max (c*(t.2+L.length+1)+s.length+T.length+A.length+S.length)
      (56+7*t.1.length+6*n+s.length+T.length+A.length+S.length+prepared.size) ≤
      factor c*(t.2+u.2+4*(1+L.length))+3*L.length+s.length+T.length+A.length+S.length
    rw [hl,factor]
    omega

end
end Lumii.PlaneCut.Ram.Halve
