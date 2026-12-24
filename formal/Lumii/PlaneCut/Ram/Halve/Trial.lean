import Lumii.PlaneCut.Ram.Halve.Decode
import Lumii.PlaneCut.Ram.Halve.Pascal

/-!
Evaluate both orientations before committing either one. The two
binomial streams have the same number of mixed future pairs, so a
constant multiple of even the first trial's charge pays for both.
-/

namespace Lumii.PlaneCut.Ram.Halve
noncomputable section
open scoped Classical
open Input Rewrite Reduce Reduce.Table

def oneRow := ((((Part.line decode).seq pascalPart).seq (Part.line slide)).seq
  pascalPart).seq (Part.line addBoth)

def term (l : ℕ) (R P : Pairs) (x : List Key) :=
  streamed l (listMixed R x) (listDiscrepancy P x)

theorem oneRow_run (i l : ℕ) (p : Key × Key) (R P : Pairs) (x : List Key) (a b : ℝ)
    (s L A S : List ℝ) :
    oneRow.Runs ⟨acc i l a b s,L,List.ofFn (row (p::R) P x) ++ A,S⟩
      ⟨acc i l (a+term l R (p::P) x) (b+term l R (p.swap::P) x) s,
        List.ofFn (pending p R P x) ++ L,A,S⟩
      (oneRow.size*(listMixed R x+2)) (43+s.length+L.length+A.length+S.length+oneRow.size) := by
  let T := List.ofFn (pending p R P x) ++ L
  let d := acc i l a b s
  let u := term l R (p::P) x
  let v := term l R (p.swap::P) x
  let m := listMixed R x
  have h₀ := decode_run i l p R P x a b s L A S
  have h₁ := pascal_run l m (listDiscrepancy (p::P) x) (trialArgs l R (p.swap::P) x d) T A S
  have h₂ := slide_run u l m (listDiscrepancy (p.swap::P) x) d T A S
  have h₃ := pascal_run l m (listDiscrepancy (p.swap::P) x) (u::d) T A S
  have h₄ := addBoth_run i l a b u v s T A S
  refine ((((h₀.join h₁).join h₂).join h₃).join h₄).mono ?_ ?_
  · simp only [oneRow,Part.seq,Nat.add_mul,m]
    have ht (n : ℕ) := Nat.le_mul_of_pos_right n (show 0 < listMixed R x+2 by omega)
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (ht _) le_rfl)
      (ht _)) le_rfl) (ht _)
  · simp only [oneRow,Part.seq,T,d,acc,trialArgs,List.length_cons,List.length_append,
      List.length_ofFn,max_le_iff]
    omega

def both := oneRow.times

private theorem trial_cons (l : ℕ) (x : List Key) (X : Masks) (R P : Pairs) :
    trial l (x::X) R P = term l R P x + trial l X R P := by
  rw [trial,List.map_cons,List.sum_cons]; rfl

theorem both_run (l : ℕ) (p : Key × Key) (R P : Pairs) (X : Masks) (a b : ℝ)
    (s L A S : List ℝ) :
    both.Runs ⟨acc X.length l a b s,L,flatten (row (p::R) P) X ++ A,S⟩
      ⟨(l:ℝ)::(a+trial l X R (p::P))::(b+trial l X R (p.swap::P))::s,
        flatten (pending p R P) X.reverse ++ L,A,S⟩
      (both.size*(cost l X R (p::P)+1))
      (43+4*X.length+s.length+L.length+A.length+S.length+both.size) := by
  have hb : both.size = Part.countGate.size+oneRow.size := by simp only [both,Part.times,Part.loop]
  induction X generalizing a b L with
  | nil =>
    have h := Part.zero_times oneRow ⟨(l:ℝ)::a::b::s,L,A,S⟩
    simp only [List.reverse_nil,flatten,List.flatMap_nil,List.nil_append,trial,List.map_nil,
      List.sum_nil,add_zero,List.length_nil,Nat.cast_zero,acc,
      show cost l [] R (p::P) = 0 from rfl,Nat.zero_add,Nat.mul_one]
    refine h.mono (by omega) ?_
    simp only [Quad.size,List.length_cons]; omega
  | cons x X ih =>
    let M := List.ofFn (pending p R P x) ++ L
    let u := term l R (p::P) x
    let v := term l R (p.swap::P) x
    let Q := flatten (row (p::R) P) X ++ A
    have ha := oneRow_run X.length l p R P x a b s L Q S
    have ht := ih (a+u) (b+v) M
    have hi : flatten (row (p::R) P) (x::X) ++ A = List.ofFn (row (p::R) P x) ++ Q :=
      List.append_assoc ..
    have ho : flatten (pending p R P) (x::X).reverse ++ L = flatten (pending p R P) X.reverse ++ M := by
      simp only [M,flatten,List.reverse_cons,List.flatMap_append,List.flatMap_cons,
        List.flatMap_nil,List.append_nil,List.append_assoc]
    rw [hi,ho,List.length_cons,trial_cons,trial_cons,← add_assoc a,← add_assoc b,cost_cons]
    have h := Part.succ_times (p := oneRow) X.length
      (x := ⟨(l:ℝ)::a::b::s,L,List.ofFn (row (p::R) P x) ++ Q,S⟩)
      (y := ⟨(l:ℝ)::(a+u)::(b+v)::s,M,Q,S⟩) ha ht
    refine h.mono ?_ ?_
    · have hq := cost_bound l x R (p::P)
      have hu := Nat.mul_le_mul_left oneRow.size hq
      have hg := Nat.le_mul_of_pos_right Part.countGate.size (show 0 < (rowTrial l R (p::P) x).2 by omega)
      have hh := Nat.add_le_add hg hu
      rw [← Nat.add_mul,← hb] at hh
      rw [Nat.add_assoc (rowTrial ..).2,Nat.mul_add both.size (rowTrial ..).2]
      exact Nat.add_le_add_right hh _
    · simp only [Quad.size,Q,M,List.length_cons,List.length_append,List.length_ofFn,
        flatten_length,max_le_iff]
      omega

end
end Lumii.PlaneCut.Ram.Halve
