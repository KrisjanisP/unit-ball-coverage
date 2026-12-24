import Lumii.PlaneCut.Ram.Rewrite.Code

/-!
Lay out the finite list of local labels in ROM. A nonlocal label
uses the address supplied by the caller. In the compiled cost bound
the program-size multiplier is independent of every input word.
-/

namespace Lumii.PlaneCut.Ram.Rewrite
noncomputable section
open Device Scan Control

variable {ι : Type}

def volume (rules : ι → Rule ι) (I : List ι) := (I.map fun i => (rules i).size).sum

def blocks (rules : ι → Rule ι) (addr : ι → ℕ) : ℕ → List ι → List Ins
  | _, [] => []
  | a, i::I => (rules i).code addr a ++ blocks rules addr (a+(rules i).size) I

theorem blocks_length (rules : ι → Rule ι) (addr : ι → ℕ) (a : ℕ) (I : List ι) :
    (blocks rules addr a I).length = volume rules I := by
  induction I generalizing a with
  | nil => rfl
  | cons i I ih =>
    rw [blocks,List.length_append,Rule.code_length,ih]
    rfl

variable [DecidableEq ι]

def address (rules : ι → Rule ι) (ext : ι → ℕ) : ℕ → List ι → ι → ℕ
  | _, [], j => ext j
  | a, i::I, j => if j = i then a else address rules ext (a+(rules i).size) I j

theorem external {rules : ι → Rule ι} {ext : ι → ℕ} {a : ℕ} {I : List ι} {i : ι}
    (h : i ∉ I) : address rules ext a I i = ext i := by
  induction I generalizing a with
  | nil => rfl
  | cons j I ih =>
    rw [List.mem_cons,not_or] at h
    rw [address,ite_eq_right h.1,ih h.2]

def code (rules : ι → Rule ι) (ext : ι → ℕ) (a : ℕ) (I : List ι) : List Ins :=
  blocks rules (address rules ext a I) a I

variable {rules : ι → Rule ι} {ext : ι → ℕ} {a : ℕ} {I : List ι} {M : Machine}

theorem code_length (rules : ι → Rule ι) (ext : ι → ℕ) (a : ℕ) (I : List ι) :
    (code rules ext a I).length = volume rules I := blocks_length ..

private theorem find {addr : ι → ℕ} {i : ι}
    (h : M.Fits a (blocks rules addr a I)) (hi : i ∈ I) :
    let b := address rules ext a I i
    M.Fits b ((rules i).code addr b) ∧ (rules i).size ≤ volume rules I := by
  induction I generalizing a with
  | nil => simp at hi
  | cons j I ih =>
    rw [blocks] at h
    rw [address,volume,List.map_cons,List.sum_cons]
    by_cases he : i = j
    · subst j
      rw [ite_eq_left rfl]
      exact ⟨h.left,Nat.le_add_right _ _⟩
    · have ht := h.right
      rw [Rule.code_length] at ht
      obtain ⟨hf,hs⟩ := ih ht ((List.mem_cons.mp hi).resolve_left he)
      rw [ite_eq_right he]
      exact ⟨hf,hs.trans (Nat.le_add_left _ _)⟩

/-- Every finite derivation reaches the specified continuation,
preserving all suffixes named in the final state. Width is bounded
even during the evaluation of nested comparisons and word transfers. -/
theorem compile {i j : ι} {x y : Stacks} {n b : ℕ} {live : ι → Prop}
    (h : M.Fits a (code rules ext a I)) (dom : ∀ l, live l → l ∈ I)
    (run : Exec rules live i x j y n b) (v : Fin 15 → ℝ) :
    let addr := address rules ext a I
    ∃ w, Trip M.step Store.width (x.store (addr i) v) (y.store (addr j) w)
      (volume rules I * n) (20+b+volume rules I) := by
  induction run generalizing v with
  | @step i j hi u t s hu he =>
    obtain ⟨hf,hs⟩ := find (ext := ext) h (dom i hi)
    obtain ⟨k,hk,w,hw⟩ := Rule.code_eq hf hu v s
    rw [he] at hw
    refine ⟨w,(M.trip_of_eq hw).mono ?_ ?_⟩
    · rw [mul_one]; exact hk.trans hs
    · rw [Quad.width]; omega
  | join _ _ ih ig =>
    obtain ⟨w,hw⟩ := ih v
    obtain ⟨z,hz⟩ := ig w
    refine ⟨z,(hw.join hz).mono ?_ ?_⟩
    · rw [Nat.mul_add]
    · omega
  | mono _ ht hb ih =>
    obtain ⟨w,hw⟩ := ih v
    exact ⟨w,hw.mono (Nat.mul_le_mul_left _ ht) (by omega)⟩

end
end Lumii.PlaneCut.Ram.Rewrite
