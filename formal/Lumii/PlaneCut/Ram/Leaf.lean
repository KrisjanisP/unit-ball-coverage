import Lumii.PlaneCut.Ram.Leaf.Address
import Lumii.PlaneCut.Ram.Leaf.Cases
import Lumii.PlaneCut.Ram.Wide

/-!
One finite ROM segment for every leaf below the fixed ratio. The code
size may be large, but depends on no part of the geometric input. It
includes the zero-row case and the final reclamation of the leaf tape.
-/

namespace Lumii.PlaneCut.Ram.Leaf
noncomputable section
open Input Direct Device Control Scan

def Result.emit {n : ℕ} (a : Result n) :=
  Wide.emit a.z ++ (Wide.emit a.y ++ Wide.emit a.x)

def body (p k : ℕ) :=
  restore (5*k) ++ (pack ++ ((solve k).emit ++ release (14+5*k) p))

def code (a p ρ : ℕ) := select (body p) a 0 ρ

variable {M : Machine} {a p ρ : ℕ}

theorem Result.emit_eq {n : ℕ} {z : Result n} (h : M.Fits a z.emit)
    (v : Fin 15 → ℝ) (L S : List ℝ) (hl : L.length = n) :
    ∃ w, M.step^[z.emit.length] (mem a v [] L [] S) =
      mem (a+z.emit.length) w (Dfs.ans (z.eval (array L hl))) L [] S := by
  unfold Result.emit at h ⊢
  let g := array L hl
  obtain ⟨v₁,h₁⟩ := Wide.emit_eq h.left v [] L [] S hl
  obtain ⟨v₂,h₂⟩ := Wide.emit_eq h.right.left v₁ [z.z.val g] L [] S hl
  obtain ⟨v₃,h₃⟩ := Wide.emit_eq h.right.right v₂ [z.y.val g,z.z.val g] L [] S hl
  refine ⟨v₃,?_⟩
  rw [Wide.iterate_append,Wide.iterate_append,h₁]
  erw [h₂,h₃]
  rw [List.length_append,List.length_append,← add_assoc,← add_assoc]
  rfl

theorem body_eq (D : Block) (h : M.Fits a (body p D.data.length))
    (ρ : ℕ) (c : Cell) (d b : ℝ) (r : Answer) (S : List ℝ) :
    ∃ w, M.step^[(body p D.data.length).length]
        (mem a (Dfs.arg c ρ 0 d b) (Dfs.ans r) [] (flatten rowWords D.data).reverse S) =
      Dfs.back p w (D.leaf c.expand b r).1 S := by
  unfold body at h ⊢
  have hr := restore_eq h.left (Dfs.arg c ρ 0 d b) (Dfs.ans r) []
    (flatten rowWords D.data).reverse S (by rw [List.length_reverse,flatten_length])
  rw [List.reverse_reverse,List.append_nil] at hr
  obtain ⟨u,hu⟩ := pack_eq h.right.left ρ D c d b r S
  unfold Dfs.entry at hu
  obtain ⟨v,hv⟩ := Result.emit_eq h.right.right.left u (tape D c b r) S (tape_length D c b r)
  rw [solve_eq] at hv
  obtain ⟨w,hw⟩ := release_eq h.right.right.right v (Dfs.ans (D.leaf c.expand b r).1)
    (tape D c b r) S (tape_length D c b r)
  refine ⟨w,?_⟩
  rw [Wide.iterate_append,Wide.iterate_append,Wide.iterate_append,hr,hu,hv,hw]
  rfl

/-- In arbitrary surrounding code the leaf returns to `p` with the
same winner as the sorted reference scan. The entire machine, not just
its final stack, is bounded at every prefix. -/
theorem code_trip (h : M.Fits a (code a p ρ))
    (D : Block) (c : Cell) (d b : ℝ) (r : Answer) (S : List ℝ) (hk : D.data.length < ρ) :
    ∃ w, Trip M.step Store.width (Dfs.entry a ρ 0 D c d b r S)
      (Dfs.back p w (D.leaf c.expand b r).1 S) (code a p ρ).length
      (23+5*ρ+(code a p ρ).length+S.length) := by
  obtain ⟨u,j,hj,hf,he⟩ := select_eq h (Dfs.arg c ρ 0 d b) (Dfs.ans r) D.data [] S hk
  simp only [zero_add,List.append_nil] at hj hf he
  obtain ⟨w,hw⟩ := body_eq D hf ρ c d b r S
  have hg : M.step^[j+(body p D.data.length).length] (Dfs.entry a ρ 0 D c d b r S) =
      Dfs.back p w (D.leaf c.expand b r).1 S := by
    rw [add_comm,Function.iterate_add_apply,Dfs.entry,he,hw]
  refine ⟨w,(M.trip_of_eq hg).mono hj ?_⟩
  rw [Dfs.entry_width,code]; omega

end
end Lumii.PlaneCut.Ram.Leaf
