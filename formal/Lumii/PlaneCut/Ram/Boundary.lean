import Lumii.PlaneCut.Ram.Boundary.Step
import Lumii.PlaneCut.Ram.Boundary.Restore
import Lumii.PlaneCut.Ram.Boundary.Queue

/-!
Consume every boundary feature, restore the active block, and emit the
child queue. The reserve is charged only once for a sweep's scratch.
-/

namespace Lumii.PlaneCut.Ram.Boundary
noncomputable section
open Input Direct Rewrite

def ready (D : Block) (F : List Cut) (U : List Cell) (ρ n : ℕ) (d b : ℝ)
    (r : Answer) (S : List ℝ) : Stacks :=
  let k := D.data.length
  ⟨frame F.length k b r (ticket U.length k ρ n d b []),
    flatten cutWords F,flatten cellWords U.reverse,flatten rowWords D.data ++ S⟩

def part := (step.times.seq restore).seq schedule

def factor := foldCost+restore.size+schedule.size+60

private theorem cost (k f u a b c : ℕ) :
    a*((f+1)*rate k)+b*(k+1)+c*(u+1) ≤ (a+b+c+60)*((f+u+1)*rate k) := by
  have hf := Nat.mul_le_mul_right (rate k) (show f+1 ≤ f+u+1 by omega)
  have hk := (floor k).trans (Nat.le_mul_of_pos_left (rate k)
    (show 0 < f+u+1 by omega))
  have hu : u+1 ≤ (f+u+1)*rate k := le_trans (by omega : u+1 ≤ f+u+1)
    (Nat.le_mul_of_pos_right _ (lt_of_lt_of_le (by omega) (floor k)))
  rw [Nat.add_mul (a+b+c),Nat.add_mul (a+b),Nat.add_mul a]
  exact le_trans (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left a hf)
    (Nat.mul_le_mul_left b hk)) (Nat.mul_le_mul_left c hu)) (Nat.le_add_right _ _)

private theorem space (k f u a b c s : ℕ) :
    max (max (a*((f+1)*(k+1))+6+0+10*u+s) (30+10*k+9+0+10*u+s+b))
      (43+16*u+0+5*k+0+s+c) ≤ (a+b+c+60)*((f+u+1)*(k+1))+s := by
  let m := (f+u+1)*(k+1)
  have hk : k+1 ≤ m := Nat.le_mul_of_pos_left _ (by omega)
  have hu : f+u+1 ≤ m := Nat.le_mul_of_pos_right _ (by omega)
  have ha := Nat.mul_le_mul_left a
    (Nat.mul_le_mul_right (k+1) (show f+1 ≤ f+u+1 by omega))
  have hb := Nat.le_mul_of_pos_right b (show 0 < m by omega)
  have hc := Nat.le_mul_of_pos_right c (show 0 < m by omega)
  rw [Nat.add_mul (a+b+c),Nat.add_mul (a+b),Nat.add_mul a]
  unfold m at *
  omega

theorem run (D : Block) (F : List Cut) (U : List Cell) (ρ n : ℕ) (d b : ℝ)
    (r : Answer) (S : List ℝ) :
    let k := D.data.length
    let m := F.length+U.length
    part.Runs (ready D F U ρ n d b r S)
      ⟨Dfs.ans (D.boundary b F r).answer,flatten rowWords D.data,[],Dfs.queue k ρ n d b U S⟩
      (factor*((m+1)*rate k)) (factor*((m+1)*(k+1))+S.length) := by
  let k := D.data.length
  let a := (D.boundary b F r).answer
  let T := ticket U.length k ρ n d b []
  let A := flatten cellWords U.reverse
  have ha := fold_run D F b r T [] A S
  have hb := restore_run D.data b (Dfs.ans a ++ T) [] A S
  have hc := schedule_run U k ρ n d b a [] (flatten rowWords D.data) [] S
  simp only [List.append_nil] at ha hb hc
  refine ((ha.join hb).join hc).mono (cost ..) ?_
  simp only [A,flatten_length,List.length_reverse,show T.length = 6 from rfl,
    show (Dfs.ans a ++ T).length = 9 from rfl,List.length_nil]
  exact space ..

end
end Lumii.PlaneCut.Ram.Boundary
