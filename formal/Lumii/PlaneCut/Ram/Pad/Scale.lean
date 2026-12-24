import Lumii.PlaneCut.Ram.Part

/-! Compute the least padding power of two, retaining the counts for padding. -/

namespace Lumii.PlaneCut.Ram.Pad
noncomputable section
open Rewrite

private inductive PowerLabel
  | init | loop | done
  deriving DecidableEq

private def powerLive (j : PowerLabel) := j ≠ .done

private def powerSend {n : ℕ} (j : PowerLabel) (d : List (Expr n)) : Tree PowerLabel n :=
  .send j ⟨d,[],[],[]⟩

private def powerRules : PowerLabel → Rule PowerLabel
  | .init => ⟨1,0,0,0,powerSend .loop [.load 0,.zero,.one]⟩
  | .loop =>
    let k : Expr 3 := .load 2
    let i : Expr 3 := .load 1
    let v : Expr 3 := .load 0
    let r := v.sub k
    ⟨3,0,0,0,.test (k.weak v)
      (powerSend .done [r,k.sub r,r,k,i,v,k])
      (powerSend .loop [k,i.add .one,v.add v])⟩
  | .done => ⟨0,0,0,0,powerSend .done []⟩

def power : Part := Part.localCode powerRules [.init,.loop]

private def loopPrefix (k i v : ℝ) : Stacks := ⟨[k,i,v],[],[],[]⟩

private theorem eval_loop (k i v : ℝ) :
    (powerRules .loop).eval (loopPrefix k i v) =
      if k ≤ v then (.done, ⟨[v-k,k-(v-k),v-k,k,i,v,k],[],[],[]⟩)
      else (.loop, loopPrefix k (i+1) (v+v)) := by
  have hg : (1 ≤ ((Expr.load (2 : Fin 3)).weak (.load 0)).val
      ((loopPrefix k i v).inputs 3)) ↔ k ≤ v := Expr.yes_weak ..
  simp only [Rule.eval,powerRules,Tree.eval,hg]
  split <;> rfl

theorem power_run (k : ℕ) (hk : 0 < k) (s L A S : List ℝ) :
    let h := Nat.clog 2 k
    let m := 2^h
    let r := m-k
    power.Runs ⟨(k:ℝ)::s,L,A,S⟩
      ⟨(r:ℝ)::((k-r:ℕ):ℝ)::(r:ℝ)::(k:ℝ)::(h:ℝ)::(m:ℝ)::(k:ℝ)::s,L,A,S⟩
      (power.size*(h+2)) (27+s.length+L.length+A.length+S.length+power.size) := by
  dsimp only
  let h := Nat.clog 2 k
  let m := 2^h
  let r := m-k
  let suffix : Stacks := ⟨s,L,A,S⟩
  let start : Stacks := ⟨[k],[],[],[]⟩
  let out : Stacks := ⟨[r,(k-r:ℕ),r,k,h,m,k],[],[],[]⟩
  let b := 7+s.length+L.length+A.length+S.length
  have hlo : k ≤ m := Nat.le_pow_clog (by decide : 1 < 2) k
  have hhi : m < 2*k := by
    change 2 ^ Nat.clog 2 k < 2*k
    by_cases hc : k = 1
    · simp [hc]
    · have hcard : 1 < k := by omega
      have hcpos := Nat.clog_pos (by decide : 1 < 2) hcard
      have hh := Nat.pow_pred_clog_lt_self (by decide : 1 < 2) hcard
      have he : (Nat.clog 2 k).pred + 1 = Nat.clog 2 k := Nat.sub_add_cancel hcpos
      rw [← he, Nat.pow_succ]
      omega
  have hr : r ≤ k := by dsimp [r]; omega
  have hb (i v : ℝ) : ((loopPrefix k i v).join suffix).size ≤ b := by
    change (s.length+3)+L.length+A.length+S.length ≤ _
    dsimp [b]
    omega
  have hloop (i : ℕ) (hi : i ≤ h) :
      Exec powerRules powerLive .loop ((loopPrefix k i (↑(2^i : ℕ))).join suffix)
        .done (out.join suffix) (h-i+1) b := by
    refine Nat.decreasingInduction (n := h) (motive := fun j _ =>
      Exec powerRules powerLive .loop ((loopPrefix k j (↑(2^j : ℕ))).join suffix)
        .done (out.join suffix) (h-j+1) b) ?_ ?_ hi
    · intro j hj ih
      have hj' : ¬ (k:ℝ) ≤ (↑(2^j : ℕ):ℝ) := by
        exact_mod_cast (not_le.mpr (Nat.pow_lt_of_lt_clog hj) : ¬ k ≤ (2:ℕ)^j)
      have step := Exec.step (rules := powerRules) (live := powerLive)
        (i := .loop) (j := .loop) (by unfold powerLive; decide)
        (loopPrefix k j (↑(2^j : ℕ))) (loopPrefix k (↑(j+1 : ℕ)) (↑(2^(j+1) : ℕ)))
        suffix ⟨rfl,rfl,rfl,rfl⟩ (by
          rw [eval_loop, ite_eq_right hj']
          rw [Nat.cast_add, Nat.cast_one, pow_succ, Nat.cast_mul, Nat.cast_ofNat, mul_two])
      refine (step.join ih).mono (by omega) ?_
      exact max_le (hb j _) le_rfl
    · have hlo' : (k:ℝ) ≤ (m:ℝ) := by exact_mod_cast hlo
      have step := Exec.step (rules := powerRules) (live := powerLive)
        (i := .loop) (j := .done) (by unfold powerLive; decide)
        (loopPrefix k h m) out suffix ⟨rfl,rfl,rfl,rfl⟩ (by
          rw [eval_loop, ite_eq_left hlo']
          dsimp only [out]
          rw [Nat.cast_sub hr, show (r:ℝ) = (m:ℝ)-k from Nat.cast_sub hlo])
      refine step.mono (by omega) (hb h m)
  have init := Exec.step (rules := powerRules) (live := powerLive)
    (i := .init) (j := .loop) (by unfold powerLive; decide)
    start (loopPrefix k (↑(0:ℕ)) (↑(2^0 : ℕ))) suffix ⟨rfl,rfl,rfl,rfl⟩
    (by simp only [Nat.cast_zero,pow_zero,Nat.cast_one]; rfl)
  have exec : Exec powerRules powerLive .init (start.join suffix)
      .done (out.join suffix) (h+2) b := by
    refine (init.join (hloop 0 (Nat.zero_le h))).mono (by omega) (max_le ?_ le_rfl)
    change (s.length+1)+L.length+A.length+S.length ≤ _
    dsimp [b]
    omega
  have run : power.Runs (start.join suffix) (out.join suffix)
      (power.size*(h+2)) (20+b+power.size) :=
    Part.local_run (r := powerRules) (I := [.loop])
      (by intro j hj; cases j <;> simp_all [powerLive]) (by decide) exec
  exact run.mono le_rfl (by dsimp [b]; omega)

end
end Lumii.PlaneCut.Ram.Pad
