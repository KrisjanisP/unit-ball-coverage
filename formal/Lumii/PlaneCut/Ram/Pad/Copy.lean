import Lumii.PlaneCut.Ram.Pad.Move
import Lumii.PlaneCut.Ram.Pad.Scale

/-! Compute the repeated prefix and copy precisely that many keys. -/

namespace Lumii.PlaneCut.Ram.Pad
noncomputable section
open Input Rewrite

def copy : Part :=
  ((Part.pass (compact true)).seq (Part.pass (compact false))).seq
    ((Part.pass (pour true)).seq (Part.pass (pour false)))

theorem copy_run (X Y : List Key) (s L A S : List ℝ) :
    let k := (X++Y).length
    copy.Runs ⟨(X.length:ℝ)::(Y.length:ℝ)::(X.length:ℝ)::(k:ℝ)::s,
        flatten TapeSort.key6 (X++Y) ++ L,A,S⟩
      ⟨s,flatten key3 ((X++Y)++X) ++ L,A,S⟩
      (copy.size*(k+1)) (24+12*k+s.length+L.length+A.length+S.length+copy.size) := by
  let k := (X++Y).length
  let B := flatten key3 X.reverse
  let C := flatten key3 Y.reverse
  have h₀ := compact_run true X ((Y.length:ℝ)::(X.length:ℝ)::(k:ℝ)::s)
    (flatten TapeSort.key6 Y ++ L) A S
  have h₁ := compact_run false Y ((X.length:ℝ)::(k:ℝ)::s) L (B++A) (B++S)
  have h₂ := pour_run true X ((k:ℝ)::s) L (C++(B++A)) S
  have h₃ := pour_run false (X++Y) s (flatten key3 X ++ L) A S
  have hb : flatten key3 (X++Y).reverse ++ A = C++(B++A) := by
    rw [List.reverse_append,flatten,List.flatMap_append,List.append_assoc]; rfl
  simp only [hb,Bool.false_eq_true,ite_false] at h₃
  dsimp only
  rw [TapeSort.flat_append,List.append_assoc]
  have hv : flatten key3 ((X++Y)++X) ++ L = flatten key3 (X++Y) ++ (flatten key3 X ++ L) := by
    rw [flatten,List.flatMap_append,List.append_assoc]; rfl
  rw [hv]
  refine ((h₀.join h₁).join (h₂.join h₃)).mono ?_ ?_
  · simp only [copy,Part.seq,Nat.add_mul,List.length_append]
    gcongr <;> omega
  · simp only [copy,Part.seq,B,C,List.length_append,List.length_reverse,flatten_length,
      List.length_cons,max_le_iff]
    omega

def extend := power.seq copy

theorem extend_run (D : Block) (hk : 0 < D.data.length) (s L A S : List ℝ) :
    let k := D.data.length
    let h := Nat.clog 2 k
    extend.Runs ⟨(k:ℝ)::s,flatten TapeSort.key6 (Listing.enumerate D.keys) ++ L,A,S⟩
      ⟨(h:ℝ)::((2^h:ℕ):ℝ)::(k:ℝ)::s,flatten key3 D.padSorted.1 ++ L,A,S⟩
      (power.size*(h+2)+copy.size*(k+1))
      (27+12*k+s.length+L.length+A.length+S.length+extend.size) := by
  let k := D.data.length
  let h := Nat.clog 2 k
  let r := 2^h-k
  let X := Listing.enumerate D.keys
  have hn : D.keys.Nonempty := Finset.card_pos.mp (by rw [Block.keys_card]; exact hk)
  have hr : r ≤ k := by
    have ht := (Reduce.pad_spec D.keys hn).2.1
    rw [(Reduce.pad_spec D.keys hn).1,Block.keys_card] at ht
    unfold r h k; omega
  have hl : X.length = k := by simp only [X,k,Listing.length,Block.keys_card]
  have hp : D.padSorted.1 = X ++ X.take r := by
    rw [D.padSorted_spec.1,Reduce.pad,Block.keys_card]
  have he := power_run k hk s (flatten TapeSort.key6 X ++ L) A S
  have hc := copy_run (X.take r) (X.drop r) ((h:ℝ)::((2^h:ℕ):ℝ)::(k:ℝ)::s) L A S
  simp only [List.take_append_drop,List.length_take,List.length_drop,hl,min_eq_left hr,← hp] at hc
  refine (he.join hc).mono le_rfl ?_
  simp only [List.length_append,flatten_length,hl,List.length_cons,extend,Part.seq,max_le_iff]
  omega

end
end Lumii.PlaneCut.Ram.Pad
