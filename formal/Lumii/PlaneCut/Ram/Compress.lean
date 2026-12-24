import Lumii.PlaneCut.Ram.Compress.Setup
import Lumii.PlaneCut.Ram.Compress.Merge
import Lumii.PlaneCut.Ram.Compress.Trim

/-!
Consume the height and power of two produced by padding. The output
is the shortened list with its length. The final table is deliberately
left to the bounded drawing routine.
-/

namespace Lumii.PlaneCut.Ram.Compress
noncomputable section
open Input Rewrite Pad

def part (a : ℕ) (p : Part) := ((setup a).seq (merge p)).seq (trim p)
def factor (a c : ℕ) := 40+2*(setup a).size+budget c+trimCost c

private theorem spent (n m h a b f x y z : ℕ) (hn : h < n) (hm : m ≤ n) :
    x*(h+3)+y*(a+1)+z*(m+b+1) ≤ (40+2*x+y+z)*(2*n+a+b+f) := by
  let w := 2*n+a+b+f
  have hx := Nat.mul_le_mul_left x (show h+3 ≤ 2*w by unfold w; omega)
  have hy := Nat.mul_le_mul_left y (show a+1 ≤ w by unfold w; omega)
  have hz := Nat.mul_le_mul_left z (show m+b+1 ≤ w by unfold w; omega)
  rw [← Nat.mul_assoc,Nat.mul_comm x 2] at hx
  rw [Nat.add_mul (40+2*x+y),Nat.add_mul (40+2*x),Nat.add_mul 40]
  unfold w at *
  omega

private theorem space (n m a b f x y z s l t u : ℕ) (hn : 0 < n) (hm : m ≤ n) :
    max (max (35+s+(3*n+l)+t+u+x) (y*(a+1)+3*n+(s+1+1)+l+t+u))
      (z*(m+b+1)+s+l+t+u) ≤
      (40+2*x+y+z)*(2*n+max (max a b) f)+s+l+t+u := by
  let w := 2*n+max (max a b) f
  have hx := Nat.le_mul_of_pos_right (2*x) (show 0 < w by unfold w; omega)
  have hy := Nat.mul_le_mul_left y (show a+1 ≤ w by unfold w; omega)
  have hz := Nat.mul_le_mul_left z (show m+b+1 ≤ w by unfold w; omega)
  rw [Nat.add_mul (40+2*x+y),Nat.add_mul (40+2*x),Nat.add_mul 40]
  unfold w at *
  omega

variable {C : Reduce.Catalogue Key} {M : Reduce.Machine C} {p : Part} {c : ℕ}

theorem run (hp : Halves M p c) (ρ h : ℕ) (hr : 0 < ρ)
    (X : List Key) (hx : X.length = 2^h) (s L A S : List ℝ) :
    let a := C.rootExp ρ
    let r := M.runPadded ρ h X
    (part a p).Runs ⟨(h:ℝ)::((2^h:ℕ):ℝ)::s,flatten key3 X ++ L,A,S⟩
      ⟨(r.kept.length:ℝ)::s,flatten key3 r.kept ++ L,A,S⟩
      (factor a c*r.spent) (factor a c*r.space+s.length+L.length+A.length+S.length) := by
  let a := C.rootExp ρ
  let b := C.mergeExp ρ h
  let Y := (M.merge b h X).out
  obtain ⟨ha,_,hab,_⟩ := C.capacity_spec ρ h hr
  have hb : C.limit ≤ 2^b := ha.trans hab
  have hy : Y.length = 2^min h b := merge_length M b h hb X hx
  have hu : Y.length ≤ X.length := by
    rw [hy,hx]
    exact Nat.pow_le_pow_right (by decide) (min_le_left _ _)
  have hn : h < X.length := hx.symm ▸ Nat.lt_two_pow_self
  have hs := setup_run a h s (flatten key3 X ++ L) A S
  have hm := merge_run hp b h hb X hx (((2^min h b:ℕ):ℝ)::((2^a:ℕ):ℝ)::s) L A S
  have ht := trim_run hp a (min h b) ha Y hy s L A S
  rw [hx] at hm
  rw [hy] at ht
  simp only [Reduce.Machine.runPadded,Reduce.Machine.shorten_zero]
  refine ((hs.join hm).join ht).mono ?_ ?_
  · rw [← hy]
    exact spent _ _ _ _ _ _ _ _ _ hn hu
  · rw [← hy,← hx,List.length_append,flatten_length]
    exact space _ _ _ _ _ _ _ _ _ _ _ _ (by omega) hu

end
end Lumii.PlaneCut.Ram.Compress
