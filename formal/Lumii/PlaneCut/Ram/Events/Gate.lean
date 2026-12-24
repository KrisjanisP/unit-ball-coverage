import Lumii.PlaneCut.Ram.Events.Buckets

/-!
Fold the grouped tape from left to right with a left-biased incumbent.
The guard reads the whole three-word header on tape 0, and forwards the
full count to the row loop. The terminator is consumed by the guard.
-/

namespace Lumii.PlaneCut.Ram.Events
noncomputable section
open Input Direct Rewrite Sweep

def better {n : ℕ} (a b u v : Expr n) : List (Expr n) :=
  [.le v b a u,.le v b b v]

private theorem better_val {n : ℕ} (a b u v : Expr n) (w : Fin n → ℝ) :
    (better a b u v).map (fun e => e.val w) =
      let r := best (a.val w,b.val w) (u.val w,v.val w)
      [r.1,r.2] := by
  simp only [better,List.map_cons,List.map_nil,Expr.val,best]
  by_cases h : v.val w ≤ b.val w
  · rw [ite_eq_left h,ite_eq_left h,ite_eq_right (not_lt.mpr h)]
  · rw [ite_eq_right h,ite_eq_right h,ite_eq_left (lt_of_not_ge h)]

def gate : Rule Bool :=
  let Z : List (Expr 13) := [.load 5,.load 4,.load 3,.load 2,.load 1,.load 0]
  let R : List (Expr 13) := better (.load 7) (.load 6) (.load 9) (.load 8)
  let d : List (Expr 13) := [.load 10,.load 9,.load 11,.load 12,.load 8,.load 8]
  ⟨10,3,0,0,.test (.weak (.load 10) .zero)
    (.send false ⟨R++Z,[],[],[]⟩) (.send true ⟨d++(Z++R),[],[],[]⟩)⟩

def commit : Rule Unit :=
  let Z : List (Expr 13) := [.load 7,.load 6,.load 5,.load 4,.load 3,.load 2]
  let R : List (Expr 13) := better (.load 1) (.load 0) (.load 11) (.load 9)
  ⟨13,0,0,0,.send () ⟨.load 10::.load 8::(R++Z),[],[],[]⟩⟩

def state (z : Segment) (x q : ℝ) (r : ℝ × ℝ) (s : List ℝ) :=
  x::q::r.1::r.2::(cut z ++ s)

def pointResult (z : Segment) (r : ℝ × ℝ) (s : List ℝ) :=
  r.1::r.2::(cut z ++ s)

def args (z : Segment) (x q : ℝ) (r : ℝ × ℝ) (n : ℕ) (t y : ℝ) : Stacks :=
  ⟨[x,q,r.1,r.2] ++ cut z,[n,t,y],[],[]⟩

def work (z : Segment) (x t y a b : ℝ) (r : ℝ × ℝ) (s : List ℝ) :=
  x::t::y::a::b::(cut z ++ r.1::r.2::s)

theorem gate_fields (z : Segment) (x q : ℝ) (r : ℝ × ℝ) (n : ℕ) (t y : ℝ) :
    gate.matchesInput (args z x q r n t y) := ⟨rfl,rfl,rfl,rfl⟩

theorem gate_stop (z : Segment) (x q : ℝ) (r : ℝ × ℝ) :
    gate.eval (args z x q r 0 z.hi z.hi) =
      (false,⟨pointResult z (best r (x,q)) [],[],[],[]⟩) := by
  rw [Rule.eval,gate,Tree.eval]
  split
  · simp only [Tree.eval,Quad.map,List.map_append,better_val,List.map_nil]
    rfl
  · rename_i h; apply False.elim; apply h
    apply (Expr.yes_weak ..).mpr
    change (↑(0:ℕ) : ℝ) ≤ 0
    simp

theorem gate_next (z : Segment) (x q : ℝ) (r : ℝ × ℝ) (n : ℕ) (t y : ℝ) (hn : 0 < n) :
    gate.eval (args z x q r n t y) =
      (true,⟨(n:ℝ)::work z x t y q q (best r (x,q)) [],[],[],[]⟩) := by
  rw [Rule.eval,gate,Tree.eval]
  split
  · rename_i h
    have ht : (n:ℝ) ≤ 0 := (Expr.yes_weak ..).mp h
    exact (not_le.mpr (by exact_mod_cast hn : (0:ℝ) < n) ht).elim
  · simp only [Tree.eval,Quad.map,List.map_append,better_val,List.map_nil]
    rfl

theorem commit_run (z : Segment) (x t y a b : ℝ) (r : ℝ × ℝ) (s L A S : List ℝ) :
    (Part.line commit).Runs ⟨work z x t y a b r s,L,A,S⟩
      ⟨state z y b (best r (t,a)) s,L,A,S⟩ (Part.line commit).size
      (33+s.length+L.length+A.length+S.length+(Part.line commit).size) := by
  have h := Part.line_run commit ⟨work z x t y a b r [],[],[],[]⟩
    ⟨state z y b (best r (t,a)) [],[],[],[]⟩ ⟨s,L,A,S⟩ ⟨rfl,rfl,rfl,rfl⟩ (by
      simp only [Rule.eval,commit,Tree.eval,Quad.map,List.map_cons,List.map_append,
        better_val,List.map_nil]
      rfl)
  refine h.mono le_rfl ?_
  rw [Quad.join_size]
  simp only [Quad.size,work,List.length_cons,List.length_append,cut_length,List.length_nil]
  omega

theorem best_assoc {α : Type} (a b c : α × ℝ) :
    best (best a b) c = best a (best b c) := by
  unfold best
  split_ifs <;> first | rfl | order

end
end Lumii.PlaneCut.Ram.Events
