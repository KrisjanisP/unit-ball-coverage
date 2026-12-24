import Lumii.PlaneCut.Ram.Compress.Steps

/-!
Compare each subtree of the physical merge with the corresponding
packet. Pending commands and sibling summaries count toward the peak
at every step. Only time adds across both recursive calls.
-/

namespace Lumii.PlaneCut.Ram.Compress
noncomputable section
open Input Rewrite Pad

variable {C : Reduce.Catalogue Key} {M : Reduce.Machine C} {p : Part} {c : ℕ}

private theorem sum_bound (B n m a d r : ℕ) (hm : m ≤ n) :
    B+B*a+B*(m+1)+B*d+(B*(m+1)+B*r) ≤ B*(3*(n+n+1)+a+d+r) := by
  have := Nat.mul_le_mul_left B hm
  rw [Nat.mul_add B _ r,Nat.mul_add B _ d,Nat.mul_add B _ a,
    Nat.mul_left_comm B 3]
  simp only [Nat.mul_add B,Nat.mul_one]
  omega

private theorem peak_bound (B n m a d r s l x y : ℕ) (hB : 60 ≤ B) (hm : m ≤ n) :
    max (max (max (max (B+s+(3*n+(3*n+l))+x+y)
      (B*a+3*n+(s+1+1+1)+(3*n+l)+x+y))
      (B+6*m+s+(3*n+l)+x+y))
      (B*d+3*n+(s+1+1)+l+(3*m+x)+y))
      (B+9*m+B*r+s+l+x+y) ≤
      B*(3*(n+n+1)+max (max a d) r)+3*(n+n)+s+l+x+y := by
  have h := Nat.mul_le_mul_right n hB
  have ha := Nat.mul_le_mul_left B ((le_max_left a d).trans (le_max_left _ r))
  have hd := Nat.mul_le_mul_left B ((le_max_right a d).trans (le_max_left _ r))
  have hr := Nat.mul_le_mul_left B (le_max_right (max a d) r)
  rw [Nat.mul_add B,Nat.mul_left_comm B 3]
  simp only [Nat.mul_add B,Nat.mul_one,max_le_iff]
  omega

theorem merge_laps (hp : Halves M p c) (b h : ℕ) (hb : C.limit ≤ 2^b)
    (X : List Key) (hx : X.length = 2^h) (s L A S : List ℝ) :
    let r := M.merge b h X
    (merge p).Laps ⟨call X.length (2^b) s,flatten key3 X ++ L,A,S⟩
      ⟨s,flatten key3 r.out ++ L,A,S⟩ (budget c*r.spent)
      (budget c*r.space+3*X.length+s.length+L.length+A.length+S.length) := by
  have stop (Y : List Key) (hy : Y.length ≤ 2^b) (s L A S : List ℝ) :
      (merge p).Laps ⟨call Y.length (2^b) s,flatten key3 Y ++ L,A,S⟩
        ⟨s,flatten key3 Y ++ L,A,S⟩ (budget c*1)
        (budget c*1+3*Y.length+s.length+L.length+A.length+S.length) := by
    refine (small p c _ _ hy s (flatten key3 Y ++ L) A S).mono (by omega) ?_
    rw [List.length_append,flatten_length]; omega
  induction h generalizing X s L A with
  | zero =>
    exact stop X (hx.le.trans (Nat.pow_le_pow_right (by decide) (Nat.zero_le b))) s L A S
  | succ h ih =>
    by_cases hlt : h < b
    · simp only [Reduce.Machine.merge,ite_eq_left hlt]
      exact stop X (hx.le.trans (Nat.pow_le_pow_right (by decide) hlt)) s L A S
    let n := 2^h
    let m := 2^b
    let Y := X.take n
    let Z := X.drop n
    let a := M.merge b h Y
    let d := M.merge b h Z
    let r := M.half (a.out++d.out)
    let R := flatten key3 Z ++ L
    let T := flatten key3 a.out.reverse ++ A
    have hn : m ≤ n := Nat.pow_le_pow_right (by decide) (by omega : b ≤ h)
    have hm : 0 < m := by unfold m; positivity
    have hl : X.length = n+n := by rw [hx,pow_succ,mul_two]
    have hy : Y.length = n := by rw [List.length_take,hl]; omega
    have hz : Z.length = n := by rw [List.length_drop,hl]; omega
    have ha : a.out.length = m := (merge_length M b h hb Y hy).trans
      (by rw [min_eq_right (by omega : b ≤ h)])
    have hd : d.out.length = m := (merge_length M b h hb Z hz).trans
      (by rw [min_eq_right (by omega : b ≤ h)])
    have h₀ := descend p c n m (by omega) s (flatten key3 Y ++ R) A S
    have h₁ := ih Y hy (wait n m s) R A
    have h₂ := suspend p c n a.out s R A S
    have h₃ := ih Z hz (pair m s) L T
    have h₄ := combine hp a.out d.out (hd.trans ha.symm) (ha.symm ▸ hm) (ha.symm ▸ hb) s L A S
    rw [hy] at h₁
    rw [ha] at h₂ h₄
    rw [hz] at h₃
    have hs := (((h₀.join h₁).join h₂).join h₃).join h₄
    have he : flatten key3 X ++ L = flatten key3 Y ++ R := by
      unfold R; rw [← List.append_assoc,← keys_append,List.take_append_drop]
    simp only [Reduce.Machine.merge,ite_eq_right hlt]
    rw [hl,he]
    refine hs.mono (sum_bound _ n m _ _ _ hn) ?_
    simp only [wait,pair,R,T,List.length_cons,List.length_append,flatten_length,
      List.length_reverse,hy,hz,ha]
    exact peak_bound _ _ _ _ _ _ _ _ _ _ (by unfold budget; omega) hn

theorem merge_run (hp : Halves M p c) (b h : ℕ) (hb : C.limit ≤ 2^b)
    (X : List Key) (hx : X.length = 2^h) (s L A S : List ℝ) :
    let r := M.merge b h X
    (merge p).Runs ⟨call X.length (2^b) (0::s),flatten key3 X ++ L,A,S⟩
      ⟨s,flatten key3 r.out ++ L,A,S⟩ (budget c*(r.spent+1))
      (budget c*(r.space+1)+3*X.length+s.length+L.length+A.length+S.length) := by
  have hl := merge_laps hp b h hb X hx (0::s) L A S
  have he := control_exit park (recover.seq p) ⟨s,flatten key3 (M.merge b h X).out ++ L,A,S⟩
  have hu : (M.merge b h X).out.length ≤ X.length := by
    rw [merge_length M b h hb X hx,hx]
    exact Nat.pow_le_pow_right (by decide) (min_le_left _ _)
  have ht : 21+active.size ≤ budget c := by unfold budget header; omega
  refine (hl he).mono ?_ ?_
  · rw [Nat.mul_succ]; omega
  · rw [Nat.mul_succ]
    simp only [List.length_cons,Quad.size,List.length_append,flatten_length]
    omega

end
end Lumii.PlaneCut.Ram.Compress
