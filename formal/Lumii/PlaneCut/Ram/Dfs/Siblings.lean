import Lumii.PlaneCut.Ram.Dfs.Link

/-!
Sequential child visits on the actual device. The tail of tape 2 is
counted once, at its own length. Work adds across siblings, whereas
each child's workspace is released before starting the next one.
-/

namespace Lumii.PlaneCut.Ram.Dfs
noncomputable section
open Input Device Control Scan Direct

def Handles (M : Machine) (l : Labels) (P : Program) (F n : ℕ)
    (D : Block) (c : Cell) (d : ℝ) :=
  ∀ (b : ℝ) (r : Answer) (S : List ℝ),
    let m := P.walk n D c d b r
    ∃ v, Trip M.step Store.width (entry l.call P.param.ρ n D c d b r S)
      (back l.ret v m.answer S) (F*m.spent) (F*m.space+S.length)

variable {M : Machine} {l : Labels} {P : Program} {F n : ℕ}

theorem siblings (g : Wiring M l P.param.ρ) (D : Block) (d b : ℝ)
    (U : List Cell) (h : ∀ c ∈ U, Handles M l P F n (D.scan c.expand).1 c d)
    (v : Fin 15 → ℝ) (r : Meter) (S : List ℝ) :
    let q := children P n D d b U r
    r.spent ≤ q.spent ∧ r.space ≤ q.space ∧
      ∃ w, Trip M.step Store.width (waiting l.visit v P.param.ρ n D d b U r.answer S)
        (back l.ret w q.answer S)
        (F*(q.spent-r.spent)+(5376*D.data.length+48)*U.length+15*D.data.length+4)
        (100+10*D.data.length+16*U.length+F*q.space+S.length) := by
  induction U generalizing v r with
  | nil =>
    obtain ⟨w,hw⟩ := g.visit.finish_trip v D r.answer S P.param.ρ n d b
    refine ⟨le_rfl,le_rfl,w,hw.mono ?_ ?_⟩
    · simp [children]
    · omega
  | cons c U ih =>
    let t := D.scan c.expand
    let a := P.walk n t.1 c d (b+t.2) r.answer
    let T := queue D.data.length P.param.ρ n d b U S
    let q := children P n D d b U (r.append a)
    have hg := g.visit.next_trip v D r.answer S c U P.param.ρ n d b
    obtain ⟨u,hu⟩ := h c (by simp) (b+t.2) r.answer (parent D T)
    obtain ⟨x,hx⟩ := return_trip g.return_ u D a.answer T
    obtain ⟨ht,hs,w,hw⟩ := ih (fun z hz => h z (List.mem_cons_of_mem _ hz)) x (r.append a)
    change r.spent+a.spent ≤ q.spent at ht
    change max a.space r.space ≤ q.space at hs
    change r.spent ≤ q.spent ∧ r.space ≤ q.space ∧ _
    refine ⟨by omega,by omega,w,((((hg.join hu).join hx).join hw)).mono ?_ ?_⟩
    · change 5343*D.data.length+42 + F*a.spent + (33*D.data.length+6) +
        (F*(q.spent-(r.spent+a.spent))+(5376*D.data.length+48)*U.length+15*D.data.length+4) ≤
        F*(q.spent-r.spent)+(5376*D.data.length+48)*(c::U).length+15*D.data.length+4
      have he : F*(q.spent-r.spent) = F*a.spent + F*(q.spent-(r.spent+a.spent)) := by
        rw [← Nat.mul_add]; congr 1; omega
      rw [he,List.length_cons,Nat.mul_succ]; omega
    · have hq := Nat.mul_le_mul_left F (max_le_iff.mp hs).1
      change max (max (max (84+10*D.data.length+T.length) (F*a.space+(parent D T).length))
        (50+5*D.data.length+T.length))
        (100+10*D.data.length+16*U.length+F*q.space+S.length) ≤
        100+10*D.data.length+16*(c::U).length+F*q.space+S.length
      simp only [parent_length,T,queue_length,List.length_cons]; omega

theorem stage_floors (P : Program) (D : Block) (c : Trapezoid) (b : ℝ) (a : Answer) :
    let z := P.stage D c b a
    (D.data.length+1)*(z.children.length+1) ≤ z.spent ∧
      1+D.data.length+z.children.length ≤ z.space := by
  have aux (k f m u v r x y t : ℕ) :
      (k+1)*(m+1) ≤ x + (t + Program.splitTime k (f+m) u v r) ∧
      1+k+m ≤ y + (t + Program.splitSlots k (f+m)) := by
    have ht : (k+1)*(m+1) ≤ 32*(f+m+1)*(k+1)*(Nat.clog 2 k+1) :=
      le_trans (by nlinarith) (Nat.le_mul_of_pos_right _ (by omega))
    have hs : 1+k+m ≤ 40*(f+m+1)*(k+1) := by nlinarith
    unfold Program.splitTime Program.splitSlots
    omega
  exact aux _ _ _ _ _ _ _ _ _

end
end Lumii.PlaneCut.Ram.Dfs
