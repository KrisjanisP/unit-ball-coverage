import Lumii.PlaneCut.Ram.Generator.Env
import Lumii.PlaneCut.Ram.Generator.ForKeys

/-!
Use a private copy of the input as the iterator. Nested generators
see the complete input, even when the caller has already visited a
prefix. All generated records accumulate on tape 2 in reverse order.
-/

namespace Lumii.PlaneCut.Ram.Generator
noncomputable section
open Input Rewrite Pad Masks

def withKey (p : Part) := ((Part.line enter).seq p).seq (Part.line leave)
def iterate (p : Part) := (withKey p).times
def price (c : ℕ) := (Part.line enter).size+(Part.line leave).size+Part.countGate.size+c+48

private theorem size_pay (n l : ℕ) (hn : 0 < n) :
    1 ≤ n*(l+1) ∧ n ≤ n*(l+1) ∧ l ≤ n*(l+1) := by
  have ha := Nat.le_mul_of_pos_right n (show 0 < l+1 by omega)
  have hb := Nat.le_mul_of_pos_left (l+1) hn
  omega

variable {E : Env} {f : Rows (push E)} {p : Part} {c : ℕ}

private theorem one_key (h : Emits (push E) f p c) (x : E.Dom) (L : List Key) (n : ℕ)
    (hl : L.length = 2*n) (hn : 0 < n) (k : Key) (i m : ℕ) (s T A S : List ℝ) :
    let X := f (x,k) L
    let t := price c*(X.length*(L.length+1))
    0 < X.length ∧
      ∃ v, Part.countGate.size+v ≤ t ∧
        (withKey p).Runs
          ⟨(i:ℝ)::frame E x m L.length s,flatten key3 L ++ T,List.ofFn (key3 k) ++ A,S⟩
          ⟨(i:ℝ)::frame E x (m+X.length) L.length s,flatten key3 L ++ T,A,
            flatten (record L) X.reverse ++ S⟩
          v (t+E.n+s.length+T.length+A.length+S.length) := by
  let X := f (x,k) L
  let R := flatten key3 L ++ T
  let w := E.words x ++ s
  let B := flatten (record L) X.reverse ++ S
  have ha := enter_run i m L.length k w R A S
  obtain ⟨hx,hb⟩ := h (x,k) L n hl hn m s T ((i:ℝ)::A) S
  simp only [frame,push_words,List.append_assoc] at hb
  have hc := leave_run i (m+X.length) L.length k w R A B
  obtain ⟨h₁,h₂,h₃⟩ := size_pay _ L.length hx
  have ht (z : ℕ) := Nat.le_mul_of_pos_right z (show 0 < (f (x,k) L).length*(L.length+1) from h₁)
  have hi := ht Part.countGate.size
  have hj := ht (Part.line enter).size
  have hk := ht (Part.line leave).size
  refine ⟨hx,_,?_,((ha.join hb).join hc).mono le_rfl ?_⟩ <;>
    simp only [price,Nat.add_mul,w,R,B,X,List.length_cons,List.length_append,flatten_length,
      List.length_reverse,Env.length,show (push E).n = E.n+3 from rfl,max_le_iff] <;> omega

theorem iterate_run (h : Emits (push E) f p c) (x : E.Dom) (L : List Key) (n : ℕ)
    (hl : L.length = 2*n) (hn : 0 < n) (Y : List Key) (m : ℕ) (s T A S : List ℝ) :
    let Z := Y.flatMap fun k => f (x,k) L
    let t := price c*(Z.length*(L.length+1))
    Y.length ≤ Z.length ∧
      (iterate p).Runs
        ⟨(Y.length:ℝ)::frame E x m L.length s,flatten key3 L ++ T,flatten key3 Y ++ A,S⟩
        ⟨frame E x (m+Z.length) L.length s,flatten key3 L ++ T,A,flatten (record L) Z.reverse ++ S⟩
        (t+Part.countGate.size)
        (t+24+Part.countGate.size+3*L.length+E.n+s.length+T.length+A.length+S.length) := by
  induction Y generalizing m S with
  | nil =>
    have ht := Part.zero_times (withKey p) ⟨frame E x m L.length s,flatten key3 L ++ T,A,S⟩
    simp only [List.flatMap_nil,List.reverse_nil,List.length_nil,Nat.cast_zero,Nat.zero_mul,
      Nat.mul_zero,Nat.zero_add,Nat.add_zero,show flatten key3 [] = [] from rfl,
      show flatten (record L) [] = [] from rfl,List.nil_append]
    refine ⟨le_rfl,ht.mono le_rfl ?_⟩
    simp only [Quad.size,frame_length,List.length_append,flatten_length]; omega
  | cons k Y ih =>
    let X := f (x,k) L
    let Z := Y.flatMap fun j => f (x,j) L
    let B := flatten (record L) X.reverse ++ S
    let Q := flatten key3 Y ++ A
    obtain ⟨hx,v,hv,hb⟩ := one_key h x L n hl hn k Y.length m s T Q S
    obtain ⟨hy,ht⟩ := ih (m+X.length) B
    have he := Part.succ_times (p := withKey p) Y.length
      (x := ⟨frame E x m L.length s,flatten key3 L ++ T,List.ofFn (key3 k) ++ Q,S⟩)
      (y := ⟨frame E x (m+X.length) L.length s,flatten key3 L ++ T,Q,B⟩) hb ht
    have ho : flatten (record L) (X++Z).reverse ++ S = flatten (record L) Z.reverse ++ B := by
      simp only [B,List.reverse_append,flatten,List.flatMap_append,List.append_assoc]
    have hi : flatten key3 (k::Y) ++ A = List.ofFn (key3 k) ++ Q := List.append_assoc ..
    dsimp only
    rw [List.flatMap_cons,ho,hi,List.length_cons,List.length_append,← Nat.add_assoc m]
    have pay (z : ℕ) : 4*z ≤ price c*(z*(L.length+1)) := by
      exact Nat.mul_le_mul (by unfold price; omega) (Nat.le_mul_of_pos_right _ (by omega))
    have ha := pay X.length
    have hd := pay Z.length
    refine ⟨by omega,he.mono ?_ ?_⟩
    · rw [Nat.add_mul,Nat.mul_add (price c)]; omega
    · rw [Nat.add_mul,Nat.mul_add (price c)]
      simp only [B,Q,Quad.size,List.length_append,flatten_length,List.length_reverse,frame_length,
        List.length_ofFn,max_le_iff]
      unfold X Z at *
      omega

theorem Emits.each (hp : Emits (push E) f p c) :
    Emits E (fun x L => L.flatMap (fun k => f (x,k) L))
      (duplicate.seq (iterate p)) (duplicate.size+price c+Part.countGate.size+48) := by
  intro x L n hl hn m s T A S
  have ha := duplicate_run L m (E.words x ++ s) T A S
  obtain ⟨hz,hb⟩ := iterate_run hp x L n hl hn L m s T A S
  let Z := L.flatMap (fun k => f (x,k) L)
  have hd : 0 < Z.length := lt_of_lt_of_le (by omega) hz
  have ht := Nat.le_mul_of_pos_left (L.length+1) hd
  have hv := Nat.mul_le_mul_left duplicate.size ht
  have hw := Nat.le_mul_of_pos_right duplicate.size (show 0 < L.length+1 by omega)
  have hg := Nat.le_mul_of_pos_right Part.countGate.size (show 0 < Z.length*(L.length+1) by omega)
  unfold Z at *
  refine ⟨hd,(ha.join hb).mono ?_ ?_⟩ <;>
    simp only [Nat.add_mul,List.length_append,Env.length,max_le_iff] <;> omega

theorem Feasible.each (h : Feasible (push E) f) :
    Feasible E (fun x L => L.flatMap (fun k => f (x,k) L)) := by
  obtain ⟨p,c,hp⟩ := h
  exact ⟨duplicate.seq (iterate p),duplicate.size+price c+Part.countGate.size+48,Emits.each hp⟩

end
end Lumii.PlaneCut.Ram.Generator
