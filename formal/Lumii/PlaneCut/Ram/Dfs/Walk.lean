import Lumii.PlaneCut.Ram.Dfs.Siblings
import Lumii.PlaneCut.Ram.Dfs.Eligible

/-!
The local machine contracts. Both are calls on numerical tapes of
the same finite ROM, with explicit return addresses and arbitrary caller
suffixes. Eligibility is defined by the geometric plan, independently of
the machine. Only one fixed-size leaf budget is needed.
-/

namespace Lumii.PlaneCut.Ram.Dfs
noncomputable section
open Input Device Control Scan Direct

def HasLeaf (M : Machine) (l : Labels) (P : Program) (C : ℕ) :=
  ∀ (D : Block) (c : Cell) (d b : ℝ) (r : Answer) (S : List ℝ),
    D.data.length < P.param.ρ →
    ∃ v, Trip M.step Store.width (entry l.leaf P.param.ρ 0 D c d b r S)
      (back l.ret v (D.leaf c.expand b r).1 S) C (C+S.length)

def HasSplit (M : Machine) (l : Labels) (P : Program) (C : ℕ) :=
  ∀ (n : ℕ) (D : Block) (c : Cell) (d b : ℝ) (r : Answer) (S : List ℝ),
    Eligible P (n+1) D c d → ¬ (D.data.length:ℝ) ≤ d/P.param.ρ →
    let z := P.stage D c.expand b r
    ∃ v, Trip M.step Store.width (entry l.split P.param.ρ n D c (d/P.param.ρ) b r S)
      (waiting l.visit v P.param.ρ n D (d/P.param.ρ) b z.children z.answer S)
      (C*z.spent) (C*z.space+S.length)

variable {M : Machine} {l : Labels} {P : Program} {C : ℕ}

private theorem split_time {k m t u C : ℕ} (ht : (k+1)*(m+1) ≤ t) (hu : t ≤ u) :
    30*k+19 + C*t + ((C+6000)*(u-t)+(5376*k+48)*m+15*k+4) ≤ (C+6000)*u := by
  have h : 30*k+19+(5376*k+48)*m+15*k+4 ≤ 6000*t := by nlinarith
  rw [Nat.mul_sub,add_mul C 6000 t]
  have h' := Nat.mul_le_mul_left (C+6000) hu
  rw [add_mul C 6000 t] at h'
  omega

private theorem split_space {k m t u s C : ℕ} (ht : 1+k+m ≤ t) :
    max (max (50+5*k+s) (C*t+s)) (100+10*k+16*m+(C+6000)*u+s) ≤
      (C+6000)*(t+u)+s := by
  rw [Nat.mul_add,add_mul C 6000 t]
  omega

/-- Every carry reuses the active tape. A split pays for all calls to
the child code and all returns, even if a child retains no rows. -/
theorem walk_trip (g : Wiring M l P.param.ρ) (leaf : HasLeaf M l P C)
    {n : ℕ} {D : Block} {c : Cell} {d : ℝ} (h : Eligible P n D c d)
    (split : 0 < n → HasSplit M l P C) :
    Handles M l P (C+6000) n D c d := by
  induction n generalizing D c d with
  | zero =>
    intro b r S
    obtain ⟨v,hv⟩ := leaf D c d b r S h.leaf
    have ht := leaf_trip g.drive P.param.ρ D c d b r S
    simp only [Program.walk]
    refine ⟨v,(ht.join hv).mono ?_ ?_⟩
    · rw [add_mul]; nlinarith
    · rw [add_mul]; apply max_le <;> nlinarith
  | succ n ih =>
    intro b r S
    have fs := split (by omega)
    have hd := dispatch_trip g.drive P.param.ρ n P.param.ratio D c d b r S
    rw [Program.walk]
    dsimp only
    by_cases hk : (D.data.length:ℝ) ≤ d/P.param.ρ
    · rw [ite_eq_left hk] at hd ⊢
      obtain ⟨v,ht⟩ := ih (h.carry hk) (fun _ => fs) b r S
      have hw := ht
      obtain ⟨_,_,_,hw⟩ := hw
      have hinit := hw 0 (Nat.zero_le _)
      rw [Function.iterate_zero_apply,entry_width] at hinit
      refine ⟨v,(hd.join ht).mono ?_ ?_⟩
      · rw [Nat.mul_add,add_mul C 6000 (1+D.data.length)]; omega
      · rw [Nat.mul_add,mul_one]; omega
    · rw [ite_eq_right hk] at hd ⊢
      let z := P.stage D c.expand b r
      let y : Meter := ⟨z.answer,z.spent,0⟩
      let q := children P n D (d/P.param.ρ) b z.children y
      obtain ⟨v,hv⟩ := fs n D c d b r S h hk
      have hh (u : Cell) (hu : u ∈ z.children) :
          Handles M l P (C+6000) n (D.scan u.expand).1 u (d/P.param.ρ) :=
        ih (h.child hk b r u hu) (fun _ => fs)
      obtain ⟨ht,_,w,hw⟩ := siblings g D (d/P.param.ρ) b z.children hh v y S
      obtain ⟨hu,hs⟩ := stage_floors P D c.expand b r
      change z.spent ≤ q.spent at ht
      refine ⟨w,((hd.join hv).join hw).mono ?_ ?_⟩
      · exact split_time (C := C) hu ht
      · exact split_space (C := C) (u := q.space) (s := S.length) hs

end
end Lumii.PlaneCut.Ram.Dfs
