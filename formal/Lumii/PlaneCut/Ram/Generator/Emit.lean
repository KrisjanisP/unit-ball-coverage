import Lumii.PlaneCut.Ram.Generator.Wires
import Lumii.PlaneCut.Ram.Generator.ReversePairs

/-!
Evaluate one gate on every slot. Read the pairs back from the end
so both fractions can be updated by prepending digits. The pass that
does this also restores the original key tape.
-/

namespace Lumii.PlaneCut.Ram.Generator
noncomputable section
open Input Rewrite Pad Masks Reduce

def fill {n : ℕ} (e : Expr (n+3)) := (Part.line (applyPair e)).times
def single {n : ℕ} (e : Expr (n+3)) := (reversePairs.seq (fill e)).seq (Part.line emitRecord)

variable {E : Env} {f : E.Dom → Key → Bool} {e : Expr (E.n+3)}

theorem fill_run (he : ∀ z k, e.val (Fin.append (E.read z) (key3 k)) = flag (f z k))
    (z : E.Dom) (m l : ℕ) (Y R : Halve.Pairs) (s T A S : List ℝ) :
    let d := frame E z m l s
    (fill e).Runs
      ⟨(Y.length:ℝ)::(List.ofFn (partialRow (f z) R) ++ d),T,flatten key3 (slots Y) ++ A,S⟩
      ⟨List.ofFn (partialRow (f z) (Y.reverse++R)) ++ d,
        flatten key3 (slots Y.reverse) ++ T,A,S⟩
      ((fill e).size*(Y.length+1))
      (33+6*Y.length+E.n+s.length+T.length+A.length+S.length+(fill e).size) := by
  have hs : (fill e).size = Part.countGate.size+(Part.line (applyPair e)).size := rfl
  let d := frame E z m l s
  induction Y generalizing R T with
  | nil =>
    have h := Part.zero_times (Part.line (applyPair e)) ⟨List.ofFn (partialRow (f z) R) ++ d,T,A,S⟩
    simp only [List.reverse_nil,List.length_nil,Nat.cast_zero,slots,List.flatMap_nil,
      show flatten key3 [] = [] from rfl,List.nil_append,Nat.zero_add,Nat.mul_one]
    refine h.mono (by omega) ?_
    simp only [d,Quad.size,List.length_append,frame_length,List.length_ofFn]; omega
  | cons p Y ih =>
    let Q := flatten key3 (slots Y) ++ A
    let B := flatten key3 [p.1,p.2] ++ T
    have hb := applyPair_run he z Y.length m l R p.1 p.2 s T Q S
    have ht := ih (p::R) B
    have h := Part.succ_times (p := Part.line (applyPair e)) Y.length
      (x := ⟨List.ofFn (partialRow (f z) R) ++ d,T,flatten key3 [p.1,p.2] ++ Q,S⟩)
      (y := ⟨List.ofFn (partialRow (f z) (p::R)) ++ d,B,Q,S⟩) hb ht
    have hi : flatten key3 (slots (p::Y)) ++ A = flatten key3 [p.1,p.2] ++ Q := by
      rw [show slots (p::Y) = [p.1,p.2] ++ slots Y from rfl,flatten,List.flatMap_append,
        List.append_assoc]; rfl
    have ho : flatten key3 (slots (p::Y).reverse) ++ T = flatten key3 (slots Y.reverse) ++ B := by
      rw [List.reverse_cons,slots,List.flatMap_append,flatten,List.flatMap_append,List.append_assoc]; rfl
    rw [hi,ho,List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons]
    refine h.mono ?_ ?_
    · rw [Nat.mul_succ (fill e).size (Y.length+1)]; omega
    · simp only [d,Q,B,Quad.size,List.length_append,List.length_cons,List.length_nil,
        frame_length,List.length_ofFn,flatten_length,slots_length,max_le_iff]
      omega

theorem single_run (he : ∀ z k, e.val (Fin.append (E.read z) (key3 k)) = flag (f z k))
    (z : E.Dom) (R : Halve.Pairs) (m : ℕ) (s T A S : List ℝ) :
    let L := slots R
    (single e).Runs ⟨frame E z m L.length s,flatten key3 L ++ T,A,S⟩
      ⟨frame E z (m+1) L.length s,flatten key3 L ++ T,A,
        List.ofFn (record L (L.filter (f z))) ++ S⟩
      ((single e).size*(R.length+1))
      (33+12*R.length+E.n+s.length+T.length+A.length+S.length+(single e).size) := by
  let V := partialRow (f z) R
  let d := E.words z ++ s
  have ha := reversePairs_run R m d T A S
  have hb := fill_run he z m (slots R).length R.reverse [] s T A S
  rw [partial_nil,List.length_reverse,List.reverse_reverse,List.append_nil] at hb
  have hc := emitRecord_run (V 0) (V 1) (V 2) m (slots R).length d
    (flatten key3 (slots R) ++ T) A S
  refine ((ha.join hb).join hc).mono ?_ ?_
  · simp only [single,Part.seq,Nat.add_mul]
    exact Nat.add_le_add le_rfl (Nat.le_mul_of_pos_right _ (by omega))
  · simp only [single,Part.seq,d,List.length_append,Env.length,flatten_length,
      slots_length,max_le_iff]; omega

theorem Emits.singleton (he : ∀ z k, e.val (Fin.append (E.read z) (key3 k)) = flag (f z k)) :
    Emits E (fun x L => [L.filter (f x)]) (single e) ((single e).size+33) := by
  intro x L n hl _ m s T A S
  obtain ⟨hv,hr⟩ := adjacent_spec L n hl
  have h := single_run he x (adjacent L) m s T A S
  rw [hv,hr] at h
  simp only [List.reverse_singleton,List.length_cons,List.length_nil,Nat.zero_add,Nat.one_mul,
    show ∀ y, flatten (record L) [y] = List.ofFn (record L y) from fun _ => List.append_nil _]
  refine ⟨by omega,h.mono ?_ ?_⟩
  · exact Nat.mul_le_mul (Nat.le_add_right ..) (by omega)
  · rw [Nat.add_mul,Nat.mul_succ (single e).size,Nat.mul_succ 33]; omega

theorem Tests.singleton (hf : Tests E f) :
    Feasible E (fun x L => [L.filter (f x)]) := by
  obtain ⟨e,he⟩ := hf
  exact ⟨single e,(single e).size+33,Emits.singleton he⟩

end
end Lumii.PlaneCut.Ram.Generator
