import Lumii.PlaneCut.Ram.Local
import Lumii.PlaneCut.Ram.Part.Choose

/-!
Compile fixed-width local calculations to relocatable parts, and dispatch
between them using the length stored at the head of the data stack.
-/

namespace Lumii.PlaneCut.Ram.Local
noncomputable section
open Generator Rewrite Filter

def transaction {α : Type} (x : α → Stacks) (d k : ℕ) : Env :=
  ⟨α,d+k+0+0,fun a => (x a).inputs _⟩

private theorem size_join_aux (u : Stacks) (S : List ℝ) :
    (u.join ⟨[],[],[],S⟩).size = u.size+S.length := by
  simp [Quad.join,Quad.size,Nat.add_assoc]

theorem transaction_part {α : Type} (x y : α → Stacks) (d k : ℕ)
    (hx : ∀ a, (x a).data.length = d ∧ (x a).left.length = k ∧
      (x a).right = [] ∧ (x a).aux = [])
    (hy : ∀ p : Path (transaction x d k), ∃ out : Quad (Expr (d+k+0+0)),
      ∀ᶠ a in p.F, out.map (fun e => e.val ((transaction x d k).read a)) = y a) :
    ∃ (q : Part) (B : ℕ), ∀ (a : α) (S : List ℝ),
      q.Runs ((x a).join ⟨[],[],[],S⟩) ((y a).join ⟨[],[],[],S⟩) B (B+S.length) := by
  obtain ⟨t,ht⟩ := tree (transaction x d k) y hy
  let r : Rule Unit := ⟨d,k,0,0,t⟩
  let q := Part.line r
  refine ⟨q,20+d+k+q.size,fun a S => ?_⟩
  obtain ⟨hd,hk,hr,ha⟩ := hx a
  have hm : r.matchesInput (x a) := ⟨hd,hk,by simp [r,hr],by simp [r,ha]⟩
  have hw : (x a).size = d+k := by simp [Quad.size,hd,hk,hr,ha]
  refine (Part.line_run r (x a) (y a) ⟨[],[],[],S⟩ hm (ht a)).mono ?_ ?_
  · change q.size ≤ 20+d+k+q.size
    omega
  · rw [size_join_aux,hw]
    change 20+(d+k+S.length)+q.size ≤ 20+d+k+q.size+S.length
    omega

private def natExpr {n : ℕ} : ℕ → Expr n
  | 0 => .zero
  | i+1 => .add (natExpr i) .one

private theorem natExpr_val {n : ℕ} (i : ℕ) (v : Fin n → ℝ) :
    (natExpr i).val v = (i : ℝ) := by
  induction i with
  | zero => rfl
  | succ i ih => simp [natExpr,Expr.val,ih,Nat.cast_succ]

private def header (i : ℕ) : Stacks := ⟨[(i : ℝ)],[],[],[]⟩

private def dispatchGuard (N : ℕ) : Rule Bool :=
  ⟨1,0,0,0,.test (.le (.load 0) (natExpr N) .one .zero)
    (.send true ⟨[.load 0],[],[],[]⟩) (.send false ⟨[.load 0],[],[],[]⟩)⟩

private theorem dispatchGuard_eval (N i : ℕ) :
    (dispatchGuard N).eval (header i) = (decide (i ≤ N),header i) := by
  have hv : (header i).inputs 1 0 = (i : ℝ) := rfl
  have hc : ((i : ℝ) ≤ (N : ℝ)) ↔ i ≤ N := by exact_mod_cast Iff.rfl
  simp only [dispatchGuard,Rule.eval,Tree.eval,Expr.val,natExpr_val,Quad.map,
    List.map_cons,List.map_nil]
  rw [hv]
  by_cases hi : i ≤ N <;> simp [hc,hi,header]

theorem dispatch {α : Type} (x y : α → Stacks) (N : ℕ) (len : α → ℕ)
    (tail : α → List ℝ) (hd : ∀ a, (x a).data = (len a:ℝ)::tail a)
    (hs : ∀ a, (x a).size ≤ 20+3*len a)
    (h : ∀ i ≤ N, ∃ (q : Part) (B : ℕ), ∀ a, len a = i → ∀ S : List ℝ,
      q.Runs ((x a).join ⟨[],[],[],S⟩) ((y a).join ⟨[],[],[],S⟩) B (B+S.length)) :
    ∃ (q : Part) (B : ℕ), ∀ a, len a ≤ N → ∀ S : List ℝ,
      q.Runs ((x a).join ⟨[],[],[],S⟩) ((y a).join ⟨[],[],[],S⟩) B (B+S.length) := by
  induction N with
  | zero =>
    obtain ⟨q,B,hq⟩ := h 0 le_rfl
    exact ⟨q,B,fun a ha => hq a (Nat.le_zero.mp ha)⟩
  | succ N ih =>
    obtain ⟨p,C,hp⟩ := ih (fun i hi => h i (by omega))
    obtain ⟨q,D,hq⟩ := h (N+1) le_rfl
    let g := dispatchGuard N
    refine ⟨Part.choose g p q,40+3*(N+1)+g.size+C+D,fun a ha S => ?_⟩
    let rest : Stacks := ⟨tail a,(x a).left,(x a).right,(x a).aux ++ S⟩
    have hj : (header (len a)).join rest = (x a).join ⟨[],[],[],S⟩ := by
      simp [header,rest,Quad.join,hd a]
    have hm : g.matchesInput (header (len a)) := by
      simp [g,dispatchGuard,Rule.matchesInput,header]
    have he : g.eval (header (len a)) = (decide (len a ≤ N),header (len a)) :=
      dispatchGuard_eval N (len a)
    have hb : (if decide (len a ≤ N) then p else q).Runs
        ((header (len a)).join rest) ((y a).join ⟨[],[],[],S⟩)
        (C+D) (C+D+S.length) := by
      rw [hj]
      by_cases hl : len a ≤ N
      · simpa [hl] using (hp a hl S).mono (by omega : C ≤ C+D)
          (by omega : C+S.length ≤ C+D+S.length)
      · simpa [hl] using (hq a (by omega) S).mono (by omega : D ≤ C+D)
          (by omega : D+S.length ≤ C+D+S.length)
    have hr := Part.choose_run hm he hb
    rw [hj] at hr
    refine hr.mono (by omega) ?_
    rw [max_le_iff,size_join_aux]
    have hsize := hs a
    constructor <;> omega

end
end Lumii.PlaneCut.Ram.Local
