import Lumii.PlaneCut.Ram.Wide

namespace Lumii.PlaneCut.Ram.Rewrite
noncomputable section
open Device Scan

/-- Collect the operand prefix and the prefixes of tapes 1 and 2 on tape 0. -/
def gather (d j k : ℕ) : List Ins :=
  (List.replicate d [.push 0]).flatten ++
    ((List.replicate j [.pop 1 0,.push 0]).flatten ++
      (List.replicate k [.pop 2 0,.push 0]).flatten)

/-- Distribute three consecutive operand prefixes to tapes 0, 1 and 2. -/
def scatter (i j k : ℕ) : List Ins :=
  (List.replicate i [.push 0]).flatten ++
    ((List.replicate j [.push 1]).flatten ++ (List.replicate k [.push 2]).flatten)

-- A block that moves one word reverses the prefix when repeated.
private theorem transfer_eq {M : Machine} (p : List Ins)
    (state : ℕ → List ℝ → List ℝ → Mem)
    (one : ∀ b x u w, M.Fits b p →
      M.step^[p.length] (state b (x::u) w) = state (b+p.length) u (x::w))
    {a : ℕ} (u : List ℝ) (h : M.Fits a (List.replicate u.length p).flatten)
    (t w : List ℝ) :
    M.step^[(List.replicate u.length p).flatten.length] (state a (u++t) w) =
      state (a+(List.replicate u.length p).flatten.length) t (u.reverse++w) := by
  induction u generalizing a w with
  | nil => simp
  | cons x u ih =>
    simp only [List.length_cons,List.replicate_succ,List.flatten_cons,List.cons_append] at h ⊢
    rw [Wide.iterate_append,one _ _ _ _ h.left,ih h.right,List.length_append,Nat.add_assoc,
      List.reverse_cons,List.append_assoc,List.singleton_append]

theorem gather_eq {M : Machine} {a : ℕ} (d x y z : List ℝ)
    (h : M.Fits a (gather d.length y.length z.length))
    (v : Fin 15 → ℝ) (s L A S : List ℝ) :
    M.step^[(gather d.length y.length z.length).length]
        (mem a v (d++s) (x++L) (y++A) (z++S)) =
      mem (a+(gather d.length y.length z.length).length) v s
        ((z.reverse ++ (y.reverse ++ (d.reverse ++ x))) ++ L) A S := by
  unfold gather at h ⊢
  have hd := transfer_eq [.push 0] (fun b u w => mem b v u w (y++A) (z++S))
    (by
      intro b r u w hf
      exact hf.line rfl ⟨Or.inl rfl,push0 ..⟩)
    d h.left s (x++L)
  have hy := transfer_eq [.pop 1 0,.push 0] (fun b u w => mem b v s w u (z++S))
    (by
      intro b r u w hf
      refine hf.line rfl ?_
      simp only [Line,pop1,push0,pc,eq_self,or_true,true_and]
      rfl)
    y h.right.left A (d.reverse ++ (x++L))
  have hz := transfer_eq [.pop 2 0,.push 0] (fun b u w => mem b v s w A u)
    (by
      intro b r u w hf
      refine hf.line rfl ?_
      simp only [Line,pop2,push0,pc,eq_self,or_true,true_and]
      rfl)
    z h.right.right S (y.reverse ++ (d.reverse ++ (x++L)))
  rw [Wide.iterate_append,Wide.iterate_append,hd,hy,hz]
  simp only [List.length_append,Nat.add_assoc,List.append_assoc]

theorem scatter_eq {M : Machine} {a : ℕ} (d x y z : List ℝ)
    (h : M.Fits a (scatter x.length y.length z.length))
    (v : Fin 15 → ℝ) (s L A S : List ℝ) :
    M.step^[(scatter x.length y.length z.length).length]
        (mem a v ((x.reverse ++ (y.reverse ++ (z.reverse ++ d))) ++ s) L A S) =
      mem (a+(scatter x.length y.length z.length).length) v (d++s)
        (x++L) (y++A) (z++S) := by
  unfold scatter at h ⊢
  have hx := transfer_eq (M := M) [.push 0] (fun b u w => mem b v u w A S)
    (by
      intro b r u w hf
      exact hf.line rfl ⟨Or.inl rfl,push0 ..⟩)
    x.reverse (by simpa only [List.length_reverse] using h.left)
    (y.reverse ++ (z.reverse ++ (d++s))) L
  have hy := transfer_eq (M := M) [.push 1] (fun b u w => mem b v u (x++L) w S)
    (by
      intro b r u w hf
      exact hf.line rfl ⟨Or.inl rfl,push1 ..⟩)
    y.reverse (by simpa only [List.length_reverse] using h.right.left)
    (z.reverse ++ (d++s)) A
  have hz := transfer_eq (M := M) [.push 2] (fun b u w => mem b v u (x++L) (y++A) w)
    (by
      intro b r u w hf
      exact hf.line rfl ⟨Or.inl rfl,push2 ..⟩)
    z.reverse (by simpa only [List.length_reverse] using h.right.right)
    (d++s) S
  simp only [List.length_reverse,List.reverse_reverse] at hx hy hz
  rw [Wide.iterate_append,Wide.iterate_append]
  simp only [List.append_assoc]
  rw [hx,hy,hz]
  simp only [List.length_append,Nat.add_assoc]

end
end Lumii.PlaneCut.Ram.Rewrite
