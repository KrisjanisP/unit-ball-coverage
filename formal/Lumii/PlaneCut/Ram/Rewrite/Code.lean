import Lumii.PlaneCut.Ram.Rewrite.Branch
import Lumii.PlaneCut.Ram.Rewrite.Shuffle

/-!
Compile a prefix rewrite to a relocatable instruction block. Instruction
counts for computing addresses depend only on syntax. Each path takes
at most the size of its block, including its jump to the next label.
-/

namespace Lumii.PlaneCut.Ram.Rewrite
noncomputable section
open Device Scan

variable {ι : Type} {n a : ℕ} {M : Machine}

def send (p : ℕ) (u : Quad (Expr n)) : List Ins :=
  emit u.distribute ++ (erase n ++
    (scatter u.left.length u.right.length u.aux.length ++ [.jump p]))

theorem send_eq {p : ℕ} {u : Quad (Expr n)} (h : M.Fits a (send p u))
    (v : Fin 15 → ℝ) (s : Stacks) (t : Fin n → ℝ) :
    ∃ w, M.step^[(send p u).length] (mem a v s.data (List.ofFn t ++ s.left) s.right s.aux) =
      ((u.map fun e => e.val t).join s).store p w := by
  let o := u.map fun e => e.val t
  unfold send at h ⊢
  obtain ⟨w,h₁⟩ := emit_eq h.left v s.data s.left s.right s.aux t
  rw [Quad.map_distribute] at h₁
  have hr : M.Fits (a+(emit u.distribute).length) (erase (List.ofFn t).length) := by
    rw [List.length_ofFn]; exact h.right.left
  obtain ⟨y,h₂⟩ := erase_eq (List.ofFn t) hr w (o.distribute ++ s.data) s.left s.right s.aux
  rw [List.length_ofFn] at h₂
  have hs : M.Fits (a+(emit u.distribute).length+(erase n).length)
      (scatter o.left.length o.right.length o.aux.length) := by
    simp only [o,Quad.map,List.length_map]; exact h.right.right.left
  have h₃ := scatter_eq o.data o.left o.right o.aux hs y s.data s.left s.right s.aux
  have hj : M.Fits (a+(emit u.distribute).length+(erase n).length+
      (scatter o.left.length o.right.length o.aux.length).length) [.jump p] := by
    simp only [o,Quad.map,List.length_map]; exact h.right.right.right
  refine ⟨y,?_⟩
  rw [Wide.iterate_append,Wide.iterate_append,Wide.iterate_append,h₁]
  erw [h₂]
  simp only [o,Quad.map,List.length_map] at h₃ hj
  erw [h₃]
  exact hj.single _ rfl

def Tree.size : Tree ι n → ℕ
  | .send _ u => (Rewrite.send 0 u).length
  | .test g y z => guardSize g + (z.size + y.size)

def Tree.code (addr : ι → ℕ) (a : ℕ) : Tree ι n → List Ins
  | .send j u => Rewrite.send (addr j) u
  | .test g y z =>
    let b := a+guardSize g
    guard g (b+z.size) ++ (z.code addr b ++ y.code addr (b+z.size))

theorem Tree.code_length (addr : ι → ℕ) (a : ℕ) (q : Tree ι n) :
    (q.code addr a).length = q.size := by
  induction q generalizing a with
  | send j u => simp only [code,size,Rewrite.send,List.length_append,List.length_cons,List.length_nil]
  | test g y z hy hz => rw [code,List.length_append,guard_length,List.length_append,hz,hy,size]

variable {addr : ι → ℕ}

theorem Tree.code_eq {q : Tree ι n} (h : M.Fits a (q.code addr a))
    (v : Fin 15 → ℝ) (s : Stacks) (t : Fin n → ℝ) :
    ∃ j ≤ q.size, ∃ w, M.step^[j] (mem a v s.data (List.ofFn t ++ s.left) s.right s.aux) =
      ((q.eval t).2.join s).store (addr (q.eval t).1) w := by
  induction q generalizing v a with
  | send i u =>
    refine ⟨(Rewrite.send (addr i) u).length,?_,send_eq h v s t⟩
    exact (code_length addr a (.send i u)).le
  | test g y z hy hz =>
    rw [code] at h
    obtain ⟨w,hw⟩ := guard_eq h.left v s.data s.left s.right s.aux t
    have hf := h.right
    rw [guard_length] at hf
    by_cases hc : 1 ≤ g.val t
    · rw [ite_eq_left hc] at hw
      have he := hf.right
      rw [code_length] at he
      obtain ⟨j,hj,r,hr⟩ := hy he w
      refine ⟨j+guardSize g,by rw [size]; omega,r,?_⟩
      rw [Function.iterate_add_apply,hw,eval,ite_eq_left hc,hr]
    · rw [ite_eq_right hc] at hw
      obtain ⟨j,hj,r,hr⟩ := hz hf.left w
      refine ⟨j+guardSize g,by rw [size]; omega,r,?_⟩
      rw [Function.iterate_add_apply,hw,eval,ite_eq_right hc,hr]

def Rule.size (r : Rule ι) := (gather r.d r.y r.z).length + r.tree.size

def Rule.code (addr : ι → ℕ) (a : ℕ) (r : Rule ι) : List Ins :=
  let p := gather r.d r.y r.z
  p ++ r.tree.code addr (a+p.length)

theorem Rule.code_length (addr : ι → ℕ) (a : ℕ) (r : Rule ι) :
    (r.code addr a).length = r.size := by
  rw [code,List.length_append,Tree.code_length,size]

theorem Rule.code_eq {r : Rule ι} (h : M.Fits a (r.code addr a)) {u : Stacks}
    (hu : r.matchesInput u) (v : Fin 15 → ℝ) (s : Stacks) :
    ∃ j ≤ r.size, ∃ w, M.step^[j] ((u.join s).store a v) =
      ((r.eval u).2.join s).store (addr (r.eval u).1) w := by
  obtain ⟨hd,hx,hy,hz⟩ := hu
  have hn : u.size = r.d+r.x+r.y+r.z := by rw [Quad.size,hd,hx,hy,hz]
  unfold code at h
  have he := h.left
  rw [← hd,← hy,← hz] at he
  have hg := gather_eq u.data u.left u.right u.aux he v s.data s.left s.right s.aux
  rw [hd,hy,hz] at hg
  obtain ⟨i,hi,w,hw⟩ := Tree.code_eq h.right v s (u.inputs _)
  rw [u.inputs_eq hn] at hw
  refine ⟨i+(gather r.d r.y r.z).length,by rw [size]; omega,w,?_⟩
  rw [Function.iterate_add_apply,Quad.store,Quad.join]
  dsimp only
  rw [hg]
  exact hw

end
end Lumii.PlaneCut.Ram.Rewrite
