import Lumii.PlaneCut.Ram.Unroll.Read
import Lumii.PlaneCut.Ram.Local.Plot

/-!
Compile fixed-width trees to relocatable parts and dispatch by the length
stored at the head of the data stack. Code and budgets depend only on syntax.
-/

namespace Lumii.PlaneCut.Ram.Unroll
open Rewrite

/-- Compile a tree for the fixed local input layout. -/
def segment (m : ℕ) (t : Tree Unit (width m)) : Part × ℕ :=
  let q := Part.line ⟨20,3*m,0,0,t⟩
  (q,20+20+3*m+q.size)

private theorem start_left_length (ρ : ℕ) (u : Local.Request) :
    (u.start ρ).left.length = 3*u.X.length := by
  simp [Local.Request.start,flatten_length]

private theorem start_size_with_suffix (ρ : ℕ) (u : Local.Request) (S : List ℝ) :
    ((u.start ρ).join ⟨[],[],[],S⟩).size = 20+3*u.X.length+S.length := by
  simp only [Quad.join,Quad.size,List.append_nil]
  change (u.start ρ).data.length+(u.start ρ).left.length+0+S.length = _
  rw [show (u.start ρ).data.length = 20 from rfl, start_left_length, Nat.add_zero]

theorem segment_runs (m ρ j : ℕ) (t : Tree Unit (width m))
    (h : ∀ u : Local.Fixed m, t.eval ((Local.source ρ m).read u) = ((),u.val.done ρ j)) :
    ∀ (u : Local.Request), u.X.length = m → ∀ S : List ℝ,
      (segment m t).1.Runs ((u.start ρ).join ⟨[],[],[],S⟩)
        ((u.done ρ j).join ⟨[],[],[],S⟩) (segment m t).2 ((segment m t).2+S.length) := by
  intro u hu S
  let r : Rule Unit := ⟨20,3*m,0,0,t⟩
  have hm : r.matchesInput (u.start ρ) :=
    ⟨rfl,by rw [start_left_length,hu],rfl,rfl⟩
  have he : r.eval (u.start ρ) = ((),u.done ρ j) := h ⟨u,hu⟩
  let q := Part.line r
  change q.Runs _ _ (20+20+3*m+q.size) (20+20+3*m+q.size+S.length)
  refine (Part.line_run r (u.start ρ) (u.done ρ j) ⟨[],[],[],S⟩ hm he).mono ?_ ?_
  · change q.size ≤ 20+20+3*m+q.size
    omega
  · rw [start_size_with_suffix,hu]
    change 20+(20+3*m+S.length)+q.size ≤ 20+20+3*m+q.size+S.length
    omega

private def lengthWord (i : ℕ) : Stacks := ⟨[(i : ℝ)],[],[],[]⟩

private def lengthGuard (N : ℕ) : Rule Bool :=
  ⟨1,0,0,0,.test (.le (.load 0) (literal N) .one .zero)
    (.send true ⟨[.load 0],[],[],[]⟩) (.send false ⟨[.load 0],[],[],[]⟩)⟩

private theorem lengthGuard_eval (N i : ℕ) :
    (lengthGuard N).eval (lengthWord i) = (decide (i ≤ N),lengthWord i) := by
  have hv : (lengthWord i).inputs 1 0 = (i : ℝ) := rfl
  have hc : ((i : ℝ) ≤ (N : ℝ)) ↔ i ≤ N := by exact_mod_cast Iff.rfl
  simp only [lengthGuard,Rule.eval,Tree.eval,Expr.val,val_literal,Quad.map,
    List.map_cons,List.map_nil]
  rw [hv]
  by_cases hi : i ≤ N <;> simp [hc,hi,lengthWord]

/-- Dispatch to one of the parts for lengths from zero through the bound. -/
def dispatchCode (code : ℕ → Part × ℕ) : ℕ → Part × ℕ
  | 0 => code 0
  | N+1 =>
    let (p,C) := dispatchCode code N
    let (q,D) := code (N+1)
    let g := lengthGuard N
    (Part.choose g p q,40+3*(N+1)+g.size+C+D)

theorem dispatchCode_runs (code : ℕ → Part × ℕ) (ρ j N : ℕ)
    (h : ∀ i ≤ N, ∀ (u : Local.Request), u.X.length = i → ∀ S : List ℝ,
      (code i).1.Runs ((u.start ρ).join ⟨[],[],[],S⟩)
        ((u.done ρ j).join ⟨[],[],[],S⟩) (code i).2 ((code i).2+S.length)) :
    ∀ (u : Local.Request), u.X.length ≤ N → ∀ S : List ℝ,
      (dispatchCode code N).1.Runs ((u.start ρ).join ⟨[],[],[],S⟩)
        ((u.done ρ j).join ⟨[],[],[],S⟩) (dispatchCode code N).2
        ((dispatchCode code N).2+S.length) := by
  induction N with
  | zero =>
    intro u hu S
    exact h 0 le_rfl u (Nat.le_zero.mp hu) S
  | succ N ih =>
    intro u hu S
    let p := (dispatchCode code N).1
    let C := (dispatchCode code N).2
    let q := (code (N+1)).1
    let D := (code (N+1)).2
    let g := lengthGuard N
    let x := lengthWord u.X.length
    let rest : Stacks :=
      ⟨(u.k:ℝ)::Dfs.saved ρ u.n u.c u.d u.b u.r,(u.start ρ).left,[],S⟩
    have hj : x.join rest = (u.start ρ).join ⟨[],[],[],S⟩ := by
      simp [x,lengthWord,rest,Quad.join,Local.Request.start]
    have hm : g.matchesInput x := ⟨rfl,rfl,rfl,rfl⟩
    have he : g.eval x = (decide (u.X.length ≤ N),x) := lengthGuard_eval N _
    have hb : (if decide (u.X.length ≤ N) then p else q).Runs
        (x.join rest) ((u.done ρ j).join ⟨[],[],[],S⟩) (C+D) (C+D+S.length) := by
      rw [hj]
      by_cases hl : u.X.length ≤ N
      · simp only [hl,decide_true,ite_true]
        exact (ih (fun i hi => h i (by omega)) u hl S).mono
          (show C ≤ C+D by omega) (show C+S.length ≤ C+D+S.length by omega)
      · simp only [hl,decide_false]
        exact (h (N+1) le_rfl u (by omega) S).mono
          (show D ≤ C+D by omega) (show D+S.length ≤ C+D+S.length by omega)
    have hr := Part.choose_run hm he hb
    rw [hj] at hr
    change (Part.choose g p q).Runs _ _
      (40+3*(N+1)+g.size+C+D) (40+3*(N+1)+g.size+C+D+S.length)
    refine hr.mono (by omega) ?_
    rw [max_le_iff,start_size_with_suffix]
    constructor <;> omega

end Lumii.PlaneCut.Ram.Unroll
