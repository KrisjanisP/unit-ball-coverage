import Lumii.PlaneCut.Ram.Halve.Vote

/-!
Run through adjacent pairs, prepending each kept key on tape 2.
The list of oriented pairs is an index of the proof. Only the current
three words of each mask survive from one vote to the next.
-/

namespace Lumii.PlaneCut.Ram.Halve
noncomputable section
open scoped Classical
open Input Rewrite Reduce Reduce.Table Pad

theorem loop_step (l : ℕ) (X : Masks) (p : Key × Key) (R P : Pairs) :
    let q := orientation l X p R P
    let u := loopCounted l X R (q::P)
    loopCounted l X (p::R) P =
      (q.1::u.1,cost l X R (p::P)+cost l X R (p.swap::P)+1+u.2) := by
  simp only [loopCounted,cost,trialCounted_spec,orientation,choice]
  split <;> rfl

theorem out_length (l : ℕ) (X : Masks) (R P : Pairs) :
    (loopCounted l X R P).1.length = R.length := by
  induction R generalizing P with
  | nil => rfl
  | cons p R ih =>
    rw [loop_step]; dsimp only
    rw [List.length_cons,List.length_cons,ih]

def rounds := vote.times

theorem rounds_run (l : ℕ) (X : Masks) (R P : Pairs) (s L A S : List ℝ) :
    let u := loopCounted l X R P
    ∃ Q : Pairs, rounds.Runs
      ⟨head R.length X.length l s,flatten key3 (slots R) ++ L,flatten (row R P) X ++ A,S⟩
      ⟨(X.length:ℝ)::(l:ℝ)::s,L,flatten (row [] Q) X ++ A,flatten key3 u.1.reverse ++ S⟩
      (rounds.size*(u.2+1))
      (55+7*X.length+6*R.length+s.length+L.length+A.length+S.length+rounds.size) := by
  have hr : rounds.size = Part.countGate.size+vote.size := by
    simp only [rounds,Part.times,Part.loop]
  induction R generalizing P S with
  | nil =>
    refine ⟨P,?_⟩
    have h := Part.zero_times vote ⟨(X.length:ℝ)::(l:ℝ)::s,L,flatten (row [] P) X ++ A,S⟩
    simp only [loopCounted,List.reverse_nil,slots,List.flatMap_nil,List.length_nil,
      show flatten key3 [] = [] from rfl,List.nil_append,head,Nat.cast_zero,Nat.zero_add,Nat.mul_one]
    refine h.mono (by omega) ?_
    simp only [Quad.size,List.length_cons,List.length_append,flatten_length]; omega
  | cons p R ih =>
    let q := orientation l X p R P
    let T := flatten key3 (slots R) ++ L
    let B := List.ofFn (key3 q.1) ++ S
    obtain ⟨Q,ht⟩ := ih (q::P) B
    have hv := vote_run R.length l p R P X s T A S
    have h := Part.succ_times (p := vote) R.length
      (x := ⟨(X.length:ℝ)::(l:ℝ)::s,flatten key3 [p.1,p.2] ++ T,flatten (row (p::R) P) X ++ A,S⟩)
      (y := ⟨(X.length:ℝ)::(l:ℝ)::s,T,flatten (row R (q::P)) X ++ A,B⟩) hv ht
    have he : flatten key3 (slots (p::R)) ++ L = flatten key3 [p.1,p.2] ++ T := by
      rw [show slots (p::R) = [p.1,p.2] ++ slots R from rfl,flatten,List.flatMap_append,
        List.append_assoc]; rfl
    have hout (Y : List Key) : flatten key3 (q.1::Y).reverse ++ S = flatten key3 Y.reverse ++ B := by
      simp only [B,List.reverse_cons,flatten,List.flatMap_append,List.flatMap_cons,
        List.flatMap_nil,List.append_nil,List.append_assoc]
    rw [loop_step]
    dsimp only
    rw [he,hout,List.length_cons]
    refine ⟨Q,h.mono ?_ ?_⟩
    · have hcost (a b u : ℕ) :
          Part.countGate.size+vote.size*(a+1)+rounds.size*(u+1) ≤
            rounds.size*(a+b+1+u+1) := by
        have hl := Nat.mul_le_mul_right a (show vote.size ≤ rounds.size by omega)
        simp only [Nat.mul_add,Nat.mul_one]
        omega
      exact hcost ..
    · simp only [Quad.size,T,B,List.length_cons,List.length_nil,List.length_append,
        List.length_ofFn,flatten_length,slots_length,max_le_iff]
      omega

end
end Lumii.PlaneCut.Ram.Halve
