import Lumii.PlaneCut.Ram.Halve.Radix

/-! Discard the mask rows, restore the selected keys, and set up the half counts. -/

namespace Lumii.PlaneCut.Ram.Halve
noncomputable section
open scoped Classical
open Input Rewrite Reduce Reduce.Table Pad

private def dropRow : Rule Unit :=
  ⟨1,0,3,0,.send () ⟨[.load 3],[],[],[]⟩⟩

private theorem dropRows_run (X : Masks) (R P : Pairs) (s L A S : List ℝ) :
    (Part.pass dropRow).Runs ⟨(X.length:ℝ)::s,L,flatten (row R P) X ++ A,S⟩
      ⟨s,L,A,S⟩ ((Part.pass dropRow).size*(X.length+1))
      (21+3*X.length+s.length+L.length+A.length+S.length+(Part.pass dropRow).size) := by
  let f : List Key → Stacks := fun x => ⟨[],[],List.ofFn (row R P x),[]⟩
  let g : List Key → Stacks := fun _ => ⟨[],[],[],[]⟩
  have h : Part.Moves dropRow f g := ⟨by intros; rfl,by intros; exact ⟨rfl,rfl,rfl,rfl⟩,
    by intros; rfl⟩
  have hn (Y : Masks) : Y.flatMap (fun _ => ([] : List ℝ)) = [] :=
    List.flatMap_eq_nil_iff.mpr (by simp)
  have hf : Quad.batch f X = ⟨[],[],flatten (row R P) X,[]⟩ := by
    simp only [f,Quad.batch,hn,flatten]
  have hg : Quad.batch g X.reverse = ⟨[],[],[],[]⟩ := by
    simp only [g,Quad.batch,hn]
  have hr := Part.pass_run h X ⟨s,L,A,S⟩
  rw [hf,hg] at hr
  refine hr.mono le_rfl ?_
  simp only [Quad.size,flatten_length,List.length_nil]
  omega

private def dropCount : Rule Unit := ⟨1,0,0,0,.send () ⟨[],[],[],[]⟩⟩

def release : Part :=
  ((Part.pass dropRow).seq (Part.line dropCount)).seq (Part.pass (Pad.pour true))

theorem release_run (X : Masks) (R P : Pairs) (Y : List Key) (l : ℕ)
    (s L A S : List ℝ) :
    release.Runs
      ⟨(X.length:ℝ)::(l:ℝ)::(Y.length:ℝ)::s,L,flatten (row R P) X ++ A,flatten key3 Y.reverse ++ S⟩
      ⟨s,flatten key3 Y ++ L,A,S⟩ (release.size*(X.length+Y.length+1))
      (28+6*(X.length+Y.length)+s.length+L.length+A.length+S.length+release.size) := by
  have h₀ := dropRows_run X R P ((l:ℝ)::(Y.length:ℝ)::s) L A (flatten key3 Y.reverse ++ S)
  have h₁ := Part.line_run dropCount ⟨[(l:ℝ)],[],[],[]⟩ ⟨[],[],[],[]⟩
    ⟨(Y.length:ℝ)::s,L,A,flatten key3 Y.reverse ++ S⟩ ⟨rfl,rfl,rfl,rfl⟩ rfl
  have h₂ := Pad.pour_run true Y s L A S
  refine ((h₀.join h₁).join h₂).mono ?_ ?_
  · simp only [release,Part.seq,Nat.add_mul]
    have ht := Nat.mul_le_mul_left (Part.line dropCount).size
      (show 1 ≤ X.length+Y.length+1 by omega)
    rw [Nat.mul_one] at ht
    exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ (by omega)) ht)
      (Nat.mul_le_mul_left _ (by omega))
  · simp only [release,Part.seq,Quad.join,Quad.size,List.length_append,List.length_cons,
      List.length_nil,flatten_length,List.length_reverse,max_le_iff]
    omega

def initCount : Rule Unit :=
  let l : Expr 2 := .load 1
  let m : Expr 2 := .load 0
  let half := l.div (.add .one .one)
  ⟨2,0,0,0,.send () ⟨[half,m,l,half],[],[],[]⟩⟩

theorem initCount_run (n m : ℕ) (s L A S : List ℝ) :
    (Part.line initCount).Runs ⟨((2*n:ℕ):ℝ)::(m:ℝ)::s,L,A,S⟩
      ⟨(n:ℝ)::(m:ℝ)::((2*n:ℕ):ℝ)::(n:ℝ)::s,L,A,S⟩ (Part.line initCount).size
      (22+s.length+L.length+A.length+S.length+(Part.line initCount).size) := by
  let l : ℝ := ((2*n:ℕ):ℝ)
  have hh : l/(1+1) = (n:ℝ) := by
    dsimp only [l]
    push_cast
    ring
  have he : initCount.eval ⟨[l,(m:ℝ)],[],[],[]⟩ =
      ((),⟨[(n:ℝ),(m:ℝ),l,(n:ℝ)],[],[],[]⟩) := by
    change ((),(⟨[l/(1+1),(m:ℝ),l,l/(1+1)],[],[],[]⟩ : Stacks)) = _
    rw [hh]
  have h := Part.line_run initCount ⟨[l,(m:ℝ)],[],[],[]⟩ _ ⟨s,L,A,S⟩
    ⟨rfl,rfl,rfl,rfl⟩ he
  refine h.mono le_rfl ?_
  simp only [Quad.join,Quad.size,List.length_append,List.length_cons,List.length_nil]
  omega

end
end Lumii.PlaneCut.Ram.Halve
