import Lumii.PlaneCut.Ram.Boundary.Feature

/-!
Fold the cut list. Pending cuts are below the current sweep on tape 0;
its scratch tapes are released before the next iteration.
-/

namespace Lumii.PlaneCut.Ram.Boundary
noncomputable section
open Input Direct Rewrite

def rate (k : ℕ) := (k+1)*(Nat.clog 2 k+1)

theorem floor (k : ℕ) : k+1 ≤ rate k := Nat.le_mul_of_pos_right _ (by omega)

def Handles (p : Part) (C : ℕ) :=
  ∀ (D : Block) (f : Cut) (n : ℕ) (b : ℝ) (r : Answer) (s L A S : List ℝ),
    let k := D.data.length
    let a := best r (D.search b f).answer
    p.Runs ⟨frame n k b r s,List.ofFn (cutWords f) ++ L,A,flatten rowWords D.data ++ S⟩
      ⟨frame n k b a s,L,A,flatten rowWords D.data ++ S⟩
      (C*rate k) (C*(k+1)+s.length+L.length+A.length+S.length)

def current (k : ℕ) (b : ℝ) (r : Answer) (s : List ℝ) := (k:ℝ)::b::(Dfs.ans r ++ s)

theorem repeat_run {p : Part} {C : ℕ} (h : Handles p C)
    (D : Block) (F : List Cut) (b : ℝ) (r : Answer) (s L A S : List ℝ) :
    let k := D.data.length
    let B := C+Part.countGate.size+30
    p.times.Runs ⟨frame F.length k b r s,flatten cutWords F ++ L,A,flatten rowWords D.data ++ S⟩
      ⟨current k b (D.boundary b F r).answer s,L,A,flatten rowWords D.data ++ S⟩
      (B*((F.length+1)*rate k)) (B*((F.length+1)*(k+1))+s.length+L.length+A.length+S.length) := by
  let k := D.data.length
  let B := C+Part.countGate.size+30
  have hr : 1 ≤ rate k := (Nat.le_add_left _ _).trans (floor k)
  have step : Part.countGate.size+C*rate k ≤ B*rate k := by
    have ht := Nat.le_mul_of_pos_right Part.countGate.size hr
    unfold B; rw [Nat.add_mul (C+_),Nat.add_mul C]; omega
  have width (n : ℕ) :
      26+6*n+5*k+Part.countGate.size+C*(k+1) ≤ B*((n+1)*(k+1)) := by
    have hh : k+1 ≤ (n+1)*(k+1) := Nat.le_mul_of_pos_left _ (by omega)
    have ht := Nat.mul_le_mul_left C hh
    have hn : n+1 ≤ (n+1)*(k+1) := Nat.le_mul_of_pos_right _ (by omega)
    have hw := Nat.le_mul_of_pos_right Part.countGate.size (show 0 < (n+1)*(k+1) by omega)
    unfold B; rw [Nat.add_mul (C+_),Nat.add_mul C]; omega
  induction F generalizing r with
  | nil =>
    have ht := Part.zero_times p ⟨current k b r s,L,A,flatten rowWords D.data ++ S⟩
    simp only [Block.boundary,List.length_nil,flatten,List.flatMap_nil,List.nil_append]
    refine ht.mono ?_ ?_
    · rw [Nat.zero_add,Nat.one_mul]; exact (Nat.le_add_right _ _).trans step
    · have h₀ := width 0
      simp only [Quad.size,current,Dfs.ans,List.length_cons,List.length_append,List.length_nil,
        flatten_length]
      unfold B k at h₀
      omega
  | cons f F ih =>
    let a := best r (D.search b f).answer
    let P := flatten cutWords F ++ L
    let W := flatten rowWords D.data ++ S
    have hb := h D f F.length b r s P A S
    have ht := ih a
    have ha := Part.succ_times (p := p) F.length
      (x := ⟨current k b r s,List.ofFn (cutWords f) ++ P,A,W⟩)
      (y := ⟨current k b a s,P,A,W⟩) hb ht
    have hc : flatten cutWords (f::F) ++ L = List.ofFn (cutWords f) ++ P := List.append_assoc ..
    rw [hc,List.length_cons,Block.boundary]
    refine ha.mono ?_ ?_
    · rw [Nat.succ_mul (F.length+1),Nat.mul_add B]
      unfold B k at *
      omega
    · have h₁ := width (F.length+1)
      have h₂ := Nat.mul_le_mul_left B
        (Nat.mul_le_mul_right (k+1) (show F.length+1 ≤ F.length+1+1 by omega))
      simp only [Quad.size,current,Dfs.ans,List.length_cons,List.length_nil,List.length_ofFn,
        P,W,List.length_append,flatten_length,max_le_iff]
      unfold B k at *
      omega

end
end Lumii.PlaneCut.Ram.Boundary
