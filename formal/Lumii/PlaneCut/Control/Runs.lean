import Lumii.PlaneCut.Control.Flow

/-!
Simulation of the recursive meters by the iterative controller. The
bound holds at every intermediate controller state, including calls with
uncleared siblings on several levels and returns from empty leaves.
-/

namespace Lumii.PlaneCut.Control
noncomputable section
open Input Direct

def Handles (P : Program) (n : ℕ) :=
  ∀ (D : Block) (c : Cell) (d b : ℝ) (a : Answer) (S : List Frame),
    let r := P.walk n D c d b a
    Travels P (.enter n D c d b a,S) (.done r,S)
      (2*r.spent) (32*r.space + saved S)

variable {P : Program} {n : ℕ}

def children (P : Program) (n : ℕ) (D : Block) (d b : ℝ) (U : List Cell) (r : Meter) : Meter :=
  U.foldl (fun r u =>
    let q := D.scan u.expand
    r.append (P.walk n q.1 u d (b+q.2) r.answer)) r

theorem visit_spec (h : Handles P n) (D : Block) (d b : ℝ) (U : List Cell)
    (s : ℕ) (r : Meter) (S : List Frame) :
    let q := children P n D d b U r
    r.spent ≤ q.spent ∧ r.space ≤ q.space ∧
      Travels P (.visit ⟨n,D,U,d,b,s,r⟩,S) (.done {q with space := s+q.space},S)
        (2*(q.spent-r.spent) + (2*D.data.length+4)*U.length + 1)
        (30+10*D.data.length+10*U.length + 32*q.space + saved S) := by
  induction U generalizing r with
  | nil =>
    refine ⟨le_rfl,le_rfl,(one P _).mono (by simp [children]) ?_⟩
    simp only [tick,size,Job.size,Pending.size,List.length_nil]
    omega
  | cons u U ih =>
    let next := D.scan u.expand
    let a := P.walk n next.1 u d (b+next.2) r.answer
    let w : Pending := ⟨n,D,U,d,b,s,r⟩
    let q := children P n D d b U (r.append a)
    have hc : Travels P (.enter n next.1 u d (b+next.2) r.answer,.more w::S)
        (.done a,.more w::S) (2*a.spent) (32*a.space + saved (.more w::S)) :=
      h _ _ _ _ _ _
    have hh := (flow_spec P w S u).join hc.after
    obtain ⟨ht,hs,hr⟩ := ih (r.append a)
    change r.spent+a.spent ≤ q.spent at ht
    change max a.space r.space ≤ q.space at hs
    change r.spent ≤ q.spent ∧ r.space ≤ q.space ∧ Travels _ _ _ _ _
    refine ⟨by omega,by omega,(hh.join hr).mono ?_ ?_⟩
    · let k := D.data.length
      change 2*k+3 + (2*a.spent+1) + (2*(q.spent-(r.spent+a.spent))+(2*k+4)*U.length+1) ≤
        2*(q.spent-r.spent)+(2*k+4)*(u::U).length+1
      rw [List.length_cons,Nat.mul_succ]; omega
    · simp only [tick,size,Job.size,saved_cons,Frame.size,Pending.size,List.length_cons,w]
      change max _ (30+10*D.data.length+10*U.length+32*q.space+saved S) ≤
        30+10*D.data.length+10*(U.length+1)+32*q.space+saved S
      omega

private theorem split_lower {k s m u v r : ℕ} (hm : m ≤ s) :
    (k+2)*m+1 ≤ Program.splitTime k s u v r ∧ 1+k+m ≤ Program.splitSlots k s := by
  have h : (k+2)*m+1 ≤ 32*(s+1)*(k+1)*(Nat.clog 2 k+1) := by
    apply le_trans _ (Nat.le_mul_of_pos_right _ (by omega))
    nlinarith [Nat.mul_le_mul_left k hm]
  have hs : 1+k+m ≤ 40*(s+1)*(k+1) := by nlinarith
  unfold Program.splitTime Program.splitSlots
  omega

private theorem stage_lower (P : Program) (D : Block) (c : Trapezoid) (b : ℝ) (a : Answer) :
    let z := P.stage D c b a
    (D.data.length+2)*z.children.length+1 ≤ z.spent ∧ 1+D.data.length+z.children.length ≤ z.space := by
  have aux (k f m u v r x y t : ℕ) :
      (k+2)*m+1 ≤ x + (t + Program.splitTime k (f+m) u v r) ∧
      1+k+m ≤ y + (t + Program.splitSlots k (f+m)) := by
    obtain ⟨ht,hs⟩ := split_lower (k := k) (u := u) (v := v) (r := r) (Nat.le_add_left m f)
    omega
  exact aux _ _ _ _ _ _ _ _ _

theorem walk_spec (P : Program) (n : ℕ) : Handles P n := by
  induction n with
  | zero =>
    intro D c d b a S
    dsimp only [Program.walk]
    apply (one P _).mono
    · omega
    · simp only [size,Job.size,tick]
      omega
  | succ n ih =>
    intro D c l b a S
    let d := l/P.param.ρ
    rw [Program.walk]
    dsimp only
    by_cases h : (D.data.length : ℝ) ≤ d
    · rw [ite_eq_left h]
      have hstep : tick P (.enter (n+1) D c l b a,S) =
          (.enter n D c d b a,.carry D.data.length::S) := by
        rw [tick]
        exact ite_eq_left h
      have ht := (ih D c d b a (.carry D.data.length::S)).after
      have g := Travels.before (.enter (n+1) D c l b a,S) (hstep.symm ▸ ht :
        Travels P (tick P (.enter (n+1) D c l b a,S)) _ _ _)
      apply g.mono
      · change 1 + (2*(P.walk n D c d b a).spent+1) ≤
          2*(1+D.data.length+(P.walk n D c d b a).spent)
        omega
      · obtain ⟨_,_,_,hw⟩ := ih D c d b a []
        have h0 : 18+5*D.data.length+0 ≤ 32*(P.walk n D c d b a).space+0 :=
          hw 0 (Nat.zero_le _)
        change max (18+5*D.data.length+saved S)
          (max (32*(P.walk n D c d b a).space+(2+saved S)) (6+saved S)) ≤
          32*(1+(P.walk n D c d b a).space)+saved S
        omega
    · rw [ite_eq_right h]
      let z := P.stage D c.expand b a
      let r : Meter := ⟨z.answer,z.spent,0⟩
      let q := children P n D d b z.children r
      have hstep : tick P (.enter (n+1) D c l b a,S) =
          (.visit ⟨n,D,z.children,d,b,z.space,r⟩,S) := by
        rw [tick]
        exact ite_eq_right h
      obtain ⟨ht,_,g⟩ := visit_spec ih D d b z.children z.space r S
      rw [← hstep] at g
      obtain ⟨ht',hs'⟩ := stage_lower P D c.expand b a
      change (D.data.length+2)*z.children.length + 1 ≤ z.spent at ht'
      change 1+D.data.length+z.children.length ≤ z.space at hs'
      change z.spent ≤ q.spent at ht
      apply (Travels.before _ g).mono
      · change 1+(2*(q.spent-z.spent)+(2*D.data.length+4)*z.children.length+1) ≤ 2*q.spent
        rw [add_mul] at ht' ⊢
        rw [mul_assoc 2]
        omega
      · change max (18+5*D.data.length+saved S)
          (30+10*D.data.length+10*z.children.length+32*q.space+saved S) ≤
          32*(z.space+q.space)+saved S
        omega

theorem execute_spec (P : Program) (L : List Row) :
    let r := P.execute L
    Travels P (beginAt L) (halt r) (2*r.spent) (32*r.space) := by
  let D := Block.ofList L
  let t := 1+6*L.length+(group L).2
  let s := 5*(L.length+1)
  let b := D.bound
  let k := D.data.length
  let n := Nat.log P.param.ρ k
  let a := (point b b,(D.data.map Row.outside).sum)
  let c := Cell.save (Trapezoid.square b)
  change Travels P (beginAt L)
    (halt ⟨(P.root D).answer,t+(P.root D).spent,s+(P.root D).space⟩)
    (2*(t+(P.root D).spent)) (32*(s+(P.root D).space))
  have ht : 1 ≤ t := by unfold t; omega
  have hs : 1+L.length ≤ s := by unfold s; omega
  by_cases he : k = 0
  · have eq : P.root D = ⟨(0,0),0,0⟩ := by rw [Program.root]; exact ite_eq_left he
    have eq' : tick P (beginAt L) = halt ⟨(0,0),t,s⟩ := by
      rw [beginAt,tick]
      exact ite_eq_left he
    rw [eq]
    simp only [add_zero]
    have g := one P (beginAt L)
    rw [eq'] at g
    apply g.mono
    · omega
    · change max (2+5*L.length+0) (6+0) ≤ 32*s
      omega
  · have eq : P.root D = P.walk n D c k 0 a := by rw [Program.root]; exact ite_eq_right he
    have eq' : tick P (beginAt L) = (.enter n D c k 0 a,[.root t s]) := by
      rw [beginAt,tick]
      exact ite_eq_right he
    have g := (walk_spec P n D c k 0 a [.root t s]).after
    rw [← eq'] at g
    rw [eq]
    apply (Travels.before _ g).mono
    · omega
    · change max (2+5*L.length+0)
        (max (32*(P.walk n D c k 0 a).space+(3+0)) (6+0)) ≤
        32*(s+(P.walk n D c k 0 a).space)
      omega

end
end Lumii.PlaneCut.Control
