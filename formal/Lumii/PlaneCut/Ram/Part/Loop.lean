import Lumii.PlaneCut.Ram.Part

/-!
Use a Boolean prefix computation to enter a segment or to leave a loop.
The count guard consumes the leading operand, restoring its predecessor
only on the path into the body.
-/

namespace Lumii.PlaneCut.Ram
noncomputable section
open Device Scan Control Rewrite

namespace Part

def loop (g : Rule Bool) (p : Part) : Part where
  size := g.size+p.size
  code a z := g.code (fun b => if b then a+g.size else z) a ++ p.code (a+g.size) a
  length _ _ := by rw [List.length_append,Rule.code_length,p.length]

variable {g : Rule Bool} {p : Part} {x y s u v : Stacks} {t b t' b' : ℕ}

theorem stop (p : Part) (s : Stacks) (hx : g.matchesInput x) (he : g.eval x = (false,y)) :
    (loop g p).Runs (x.join s) (y.join s) g.size (20+(x.join s).size+g.size) := by
  intro M a i hf w
  unfold loop at hf
  obtain ⟨k,hk,r,hr⟩ := Rule.code_eq hf.left hx w s
  rw [he] at hr
  refine ⟨r,(M.trip_of_eq hr).mono hk ?_⟩
  rw [Quad.width]; omega

theorem next (hx : g.matchesInput x) (he : g.eval x = (true,y))
    (body : p.Runs (y.join s) u t b) (tail : (loop g p).Runs u v t' b') :
    (loop g p).Runs (x.join s) v (g.size+t+t') (max (20+(x.join s).size+g.size) (max b b')) := by
  intro M a i hf w
  have h := hf
  unfold loop at h
  obtain ⟨k,hk,r,hr⟩ := Rule.code_eq h.left hx w s
  rw [he] at hr
  have hb := h.right
  rw [Rule.code_length] at hb
  obtain ⟨r',hr'⟩ := body hb r
  obtain ⟨r'',hr''⟩ := tail hf r'
  refine ⟨r'',((M.trip_of_eq hr).join (hr'.join hr'')).mono (by omega) ?_⟩
  rw [Quad.width]; omega

def countGate : Rule Bool :=
  ⟨1,0,0,0,.test (.weak (.load 0) .zero) (.send false ⟨[],[],[],[]⟩)
    (.send true ⟨[.sub (.load 0) .one],[],[],[]⟩)⟩

def times (p : Part) := loop countGate p

def counted (n : ℕ) (x : Stacks) : Stacks := {x with data := (n:ℝ)::x.data}

theorem counted_size (n : ℕ) (x : Stacks) : (counted n x).size = x.size+1 := by
  simp only [counted,Quad.size,List.length_cons]; omega

theorem zero_times (p : Part) (x : Stacks) :
    p.times.Runs (counted 0 x) x countGate.size (21+x.size+countGate.size) := by
  have h := stop (g := countGate) (x := ⟨[0],[],[],[]⟩) (y := ⟨[],[],[],[]⟩)
    p x ⟨rfl,rfl,rfl,rfl⟩ (by
      rw [Rule.eval,countGate,Tree.eval]
      split
      · rfl
      · rename_i h; exact (h ((Expr.yes_weak ..).mpr le_rfl)).elim)
  rw [counted,Nat.cast_zero]
  refine h.mono le_rfl ?_
  simp only [Quad.join,Quad.size,List.length_append,List.length_cons,List.length_nil]; omega

theorem succ_times (n : ℕ)
    (body : p.Runs (counted n x) (counted n y) t b)
    (tail : p.times.Runs (counted n y) u t' b') :
    p.times.Runs (counted (n+1) x) u (countGate.size+t+t')
      (max (21+x.size+countGate.size) (max b b')) := by
  let k := ((n+1:ℕ):ℝ)
  have hp : ¬ k ≤ 0 := not_le.mpr (by unfold k; positivity)
  have he : countGate.eval ⟨[k],[],[],[]⟩ = (true,⟨[(n:ℝ)],[],[],[]⟩) := by
    rw [Rule.eval,countGate,Tree.eval]
    split
    · rename_i h; exact (hp ((Expr.yes_weak ..).mp h)).elim
    · change (true, (⟨[k-1],[],[],[]⟩ : Stacks)) = _
      simp [k]
  have h := next (s := x) ⟨rfl,rfl,rfl,rfl⟩ he body tail
  refine h.mono le_rfl ?_
  simp only [Quad.join,Quad.size,List.length_append,List.length_cons,List.length_nil]; omega

end Part
end
end Lumii.PlaneCut.Ram
