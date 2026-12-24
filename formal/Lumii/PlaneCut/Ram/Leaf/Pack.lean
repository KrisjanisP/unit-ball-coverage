import Lumii.PlaneCut.Ram.Dfs.ABI

/-!
Prepare tape 0 for the leaf routine and release it afterwards. Tape 2
keeps the caller's saved state throughout.
-/

namespace Lumii.PlaneCut.Ram.Leaf
noncomputable section
open Input Direct Device Control Scan

def tape (D : Block) (c : Cell) (b : ℝ) (r : Answer) : List ℝ :=
  b :: (Dfs.ans r ++ (List.ofFn (cellWords c) ++ flatten rowWords D.data))

theorem tape_length (D : Block) (c : Cell) (b : ℝ) (r : Answer) :
    (tape D c b r).length = 14+5*D.data.length := by
  simp only [tape,Dfs.ans,List.length_cons,List.length_nil,List.length_append,
    List.length_ofFn,flatten_length]
  omega

def pack : List Ins :=
  [.save 10,.save 11,.save 13,
   .scalar (.load 9),.push 0,.scalar (.load 8),.push 0,.scalar (.load 7),.push 0,
   .scalar (.load 6),.push 0,.scalar (.load 5),.push 0,.scalar (.load 4),.push 0,
   .scalar (.load 3),.push 0,.scalar (.load 2),.push 0,.scalar (.load 1),.push 0,
   .scalar (.load 0),.push 0,.scalar (.load 13),.push 0,.scalar (.load 11),.push 0,
   .scalar (.load 10),.push 0,.scalar (.load 12),.push 0]

theorem pack_eq {M : Machine} {a : ℕ} (h : M.Fits a pack) (ρ : ℕ) (D : Block)
    (c : Cell) (d b : ℝ) (r : Answer) (S : List ℝ) :
    ∃ w, M.step^[pack.length] (Dfs.entry a ρ 0 D c d b r S) =
      mem (a+pack.length) w [] (tape D c b r) [] S := by
  let w := Function.update (Function.update (Function.update (Dfs.arg c ρ 0 d b)
    10 (r.1 0)) 11 (r.1 1)) 13 r.2
  refine ⟨w,h.line rfl ?_⟩
  simp only [Dfs.entry,Dfs.ans,pack,Line,save,load,push0,pc,or_true,true_and,eq_self]
  simp only [tape,Dfs.ans,List.ofFn_succ,List.ofFn_zero,List.cons_append,List.nil_append]
  rfl

def release : ℕ → ℕ → List Ins
  | 0, p => [.jump p]
  | k+1, p => [.pop 0 0,.save 14] ++ release k p

theorem release_eq {M : Machine} {a k p : ℕ} (h : M.Fits a (release k p))
    (v : Fin 15 → ℝ) (s L S : List ℝ) (hl : L.length = k) :
    ∃ w, M.step^[(release k p).length] (mem a v s L [] S) = mem p w s [] [] S := by
  induction k generalizing a v L with
  | zero =>
    have he : L = [] := List.length_eq_zero_iff.mp hl
    subst L
    exact ⟨v,h.single (mem a v s [] [] S) rfl⟩
  | succ k ih =>
    cases L with
    | nil => simp at hl
    | cons x L =>
      have hf : M.Fits a ([.pop 0 0,.save 14] ++ release k p) := h
      have he : M.step^[2] (mem a v s (x::L) [] S) =
          mem (a+2) (Function.update v 14 x) s L [] S := by
        refine hf.left.line rfl ?_
        simp only [Line,pop0,save,pc,or_true,true_and,eq_self]
      obtain ⟨w,hw⟩ := ih hf.right (Function.update v 14 x) L (Nat.succ.inj hl)
      refine ⟨w,?_⟩
      rw [release,List.length_append,show ([.pop 0 0,.save 14] : List Ins).length = 2
        from rfl,Nat.add_comm 2,Function.iterate_add_apply,he]
      exact hw

end
end Lumii.PlaneCut.Ram.Leaf
