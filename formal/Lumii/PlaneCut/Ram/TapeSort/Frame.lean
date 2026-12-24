import Lumii.PlaneCut.Ram.TapeSort.Code

/-!
Saved count pairs and return tags. A call has no access to the caller's
stack suffix below its own tag. The two recursive calls reuse the same
pair of saved lengths.
-/

namespace Lumii.PlaneCut.Ram.TapeSort
noncomputable section
open Rewrite

theorem finish_run (p : E) (s L A S : List ℝ) :
    Run p .ret (stack (0::s) L A S) .done (stack s L A S)
      1 (1+s.length+L.length+A.length+S.length) := by
  have h := atom (p := p) (i := .ret) (j := .done)
    (stack [0] [] [] []) (stack [] [] [] []) (stack s L A S)
    (by unfold live; decide) ⟨rfl,rfl,rfl,rfl⟩ (by
      simp only [Rule.eval,rules,Tree.eval,weak_branch]
      split
      · rfl
      · rename_i h; exact (h le_rfl).elim)
  refine h.mono le_rfl ?_
  change s.length+1+L.length+A.length+S.length ≤ _
  omega

theorem after_right (p : E) (x y : ℝ) (s L A S : List ℝ) :
    Run p .ret (stack (1::x::y::s) L A S) .unpack (stack (x::1::x::y::s) L A S)
      2 (3+s.length+L.length+A.length+S.length) := by
  have h := atom (p := p) (i := .ret) (j := .rightDone)
    (stack [1] [] [] []) (stack [] [] [] []) (stack (x::y::s) L A S)
    (by unfold live; decide) ⟨rfl,rfl,rfl,rfl⟩ (by
      simp only [Rule.eval,rules,Tree.eval,weak_branch]
      split
      · rename_i h; exact (not_le.mpr one_pos h).elim
      · split
        · rfl
        · rename_i h; exact (h le_rfl).elim)
  have g := atom (p := p) (i := .rightDone) (j := .unpack)
    (stack [x,y] [] [] []) (stack [x,1,x,y] [] [] []) (stack s L A S)
    (by unfold live; decide) ⟨rfl,rfl,rfl,rfl⟩ rfl
  refine (h.join g).mono le_rfl ?_
  change max (s.length+3+L.length+A.length+S.length)
    (s.length+2+L.length+A.length+S.length) ≤ _
  omega

theorem enter_left (p : E) (x y : ℝ) (s L A S : List ℝ) :
    Run p .leftCall (stack (x::y::s) L A S) .enter (stack (x::(1+1)::x::y::s) L A S)
      1 (2+s.length+L.length+A.length+S.length) := by
  have h := atom (p := p) (i := .leftCall) (j := .enter)
    (stack [x,y] [] [] []) (stack [x,1+1,x,y] [] [] []) (stack s L A S)
    (by unfold live; decide) ⟨rfl,rfl,rfl,rfl⟩ rfl
  refine h.mono le_rfl ?_
  change s.length+2+L.length+A.length+S.length ≤ _
  omega

theorem after_left (p : E) (x y : ℝ) (s L A S : List ℝ) :
    Run p .ret (stack ((1+1)::x::y::s) L A S) .spill
      (stack (x::x::x::y::(x+y)::0::s) L A S) 2 (3+s.length+L.length+A.length+S.length) := by
  have h := atom (p := p) (i := .ret) (j := .leftDone)
    (stack [1+1] [] [] []) (stack [] [] [] []) (stack (x::y::s) L A S)
    (by unfold live; decide) ⟨rfl,rfl,rfl,rfl⟩ (by
      simp only [Rule.eval,rules,Tree.eval,weak_branch]
      split
      · rename_i h; exact (not_le.mpr (by norm_num : (0:ℝ) < 1+1) h).elim
      · split
        · rename_i h; exact (not_le.mpr (by norm_num : (1:ℝ) < 1+1) h).elim
        · rfl)
  have g := atom (p := p) (i := .leftDone) (j := .spill)
    (stack [x,y] [] [] []) (stack [x,x,x,y,x+y,0] [] [] []) (stack s L A S)
    (by unfold live; decide) ⟨rfl,rfl,rfl,rfl⟩ rfl
  refine (h.join g).mono le_rfl ?_
  change max (s.length+3+L.length+A.length+S.length)
    (s.length+2+L.length+A.length+S.length) ≤ _
  omega

/-- A bound for the complete descent through a run of `n` records.
Every nontrivial call pays for its transfers and frame operations. -/
def bill (n : ℕ) := 20*n*(Nat.clog 2 n+1)+1

theorem bill_split {x y : ℕ} (hl : y ≤ x) (hu : x ≤ y+1) (hy : 0 < y) :
    bill x + bill y + 8*x + 4*(x+y) + 12 ≤ bill (x+y) := by
  let k := Nat.clog 2 (x+y)-1
  have hk : Nat.clog 2 (x+y) = k+1 := by
    have := Nat.clog_pos (b := 2) (n := x+y) (by decide) (by omega)
    unfold k; omega
  have hn : x+y ≤ 2^k * 2 := by rw [← pow_succ,← hk]; exact Nat.le_pow_clog (by decide) _
  have hx : Nat.clog 2 x ≤ k := Nat.clog_le_of_le_pow (by omega)
  have hy' : Nat.clog 2 y ≤ k := Nat.clog_le_of_le_pow (by omega)
  have hb : 20*x*(Nat.clog 2 x+1) + 20*y*(Nat.clog 2 y+1) ≤ 20*(x+y)*(k+1) := by
    rw [Nat.mul_add 20, Nat.add_mul]
    gcongr
  unfold bill
  rw [hk,Nat.mul_succ (20*(x+y)) (k+1)]
  omega

end
end Lumii.PlaneCut.Ram.TapeSort
