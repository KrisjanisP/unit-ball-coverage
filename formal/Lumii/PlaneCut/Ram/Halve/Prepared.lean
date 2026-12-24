import Lumii.PlaneCut.Ram.Halve.Loop
import Lumii.PlaneCut.Ram.Halve.Release

/-!
Halve an even-length list given its initial mask summaries. Time pays
for loading and releasing the rows once, and for each of the trials
charged by the list program. The width bound does not include that sum.
-/

namespace Lumii.PlaneCut.Ram.Halve
noncomputable section
open scoped Classical
open Input Rewrite Reduce Reduce.Table Pad

def prepared := ((Part.line initCount).seq rounds).seq release

def initial (L : List Key) (X : Masks) (s T A S : List ℝ) : Stacks :=
  ⟨(L.length:ℝ)::(X.length:ℝ)::s,flatten key3 L ++ T,
    flatten (row (adjacent L) []) X ++ A,S⟩

theorem prepared_run (L : List Key) (n : ℕ) (hn : L.length = 2*n)
    (X : Masks) (s T A S : List ℝ) :
    let u := loopCounted L.length X (adjacent L) []
    prepared.Runs (initial L X s T A S) ⟨s,flatten key3 u.1 ++ T,A,S⟩
      (prepared.size*(u.2+X.length+n+1))
      (56+7*X.length+6*n+s.length+T.length+A.length+S.length+prepared.size) := by
  obtain ⟨he,hx⟩ := adjacent_spec L n hn
  let R := adjacent L
  let l := L.length
  let Y := (loopCounted l X R []).1
  have hy : Y.length = n := (out_length ..).trans hx
  have h₀ := initCount_run n X.length s (flatten key3 L ++ T) (flatten (row R []) X ++ A) S
  rw [← hn] at h₀
  obtain ⟨Q,h₁⟩ := rounds_run l X R [] ((n:ℝ)::s) T A S
  have h₂ := release_run X [] Q Y l s T A S
  rw [show R.length = n from hx,show slots R = L from he] at h₁
  rw [hy] at h₂
  refine ((h₀.join h₁).join h₂).mono ?_ ?_
  · simp only [prepared,Part.seq,Nat.add_mul,l,R]
    exact Nat.add_le_add (Nat.add_le_add (Nat.le_mul_of_pos_right _ (by omega))
      (Nat.mul_le_mul_left _ (by omega))) (Nat.mul_le_mul_left _ (by omega))
  · simp only [prepared,Part.seq,List.length_cons,List.length_append,flatten_length,hn,max_le_iff]
    omega

end
end Lumii.PlaneCut.Ram.Halve
