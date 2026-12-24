import Lumii.PlaneCut.Ram.Part

/-!
Conditional composition of two relocatable segments with a common return
address. The prefix computation may prepare different arguments on the
two paths.
-/

namespace Lumii.PlaneCut.Ram.Part
noncomputable section
open Device Scan Control Rewrite

def choose (g : Rule Bool) (p q : Part) : Part where
  size := g.size+(p.size+q.size)
  code a z := g.code (fun b => if b then a+g.size else a+g.size+p.size) a ++
    (p.code (a+g.size) z ++ q.code (a+g.size+p.size) z)
  length _ _ := by rw [List.length_append,Rule.code_length,List.length_append,p.length,q.length]

theorem choose_run {g : Rule Bool} {p q : Part} {x y s u : Stacks} {t b : ℕ} {flag : Bool}
    (hx : g.matchesInput x) (he : g.eval x = (flag,y))
    (body : (if flag then p else q).Runs (y.join s) u t b) :
    (choose g p q).Runs (x.join s) u (g.size+t) (max (20+(x.join s).size+g.size) b) := by
  intro M a i hf v
  unfold choose at hf
  obtain ⟨k,hk,w,hw⟩ := Rule.code_eq hf.left hx v s
  rw [he] at hw
  have hr := hf.right
  rw [Rule.code_length] at hr
  have hb : M.Fits (if flag then a+g.size else a+g.size+p.size)
      ((if flag then p else q).code (if flag then a+g.size else a+g.size+p.size) i) := by
    cases flag
    · have hq := hr.right
      rw [p.length] at hq
      exact hq
    · exact hr.left
  obtain ⟨r,h⟩ := body hb w
  refine ⟨r,((M.trip_of_eq hw).join h).mono (by omega) ?_⟩
  rw [Quad.width]; omega

end
end Lumii.PlaneCut.Ram.Part
