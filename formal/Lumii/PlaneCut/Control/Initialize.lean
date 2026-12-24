import Lumii.PlaneCut.Control.Boot

/-!
The scheduling loop uses only multiplication, comparison and increment.
It reaches the same first task as the grouped reference implementation.
-/

namespace Lumii.PlaneCut.Control.Boot
noncomputable section
open Input Direct
variable (P : Program) (D : Block)

private def launch (n t k : ℕ) (x v : ℝ) :=
  live (CPU.load (.enter (Nat.log P.param.ρ k) D (Cell.save (Trapezoid.square x)) k 0
    (point x x,v),[.root (1+6*n+t) (5*(n+1))]))

private theorem scale_spec (n t k : ℕ) (x v : ℝ) (hk : k ≠ 0)
    (i j : ℕ) (h : i+j = Nat.log P.param.ρ k) :
    Trip (next P) width (.scale D n t k x v i (P.param.ρ^i))
      (launch P D n t k x v) (j+1) (24+5*D.data.length) := by
  have hr : 1 < P.param.ρ := P.param.ratio
  induction j generalizing i with
  | zero =>
    rw [add_zero] at h
    subst i
    have ht := Nat.lt_pow_succ_log_self hr k
    rw [pow_succ] at ht
    have g := Trip.single (next P) width
      (.scale D n t k x v (Nat.log P.param.ρ k) (P.param.ρ ^ Nat.log P.param.ρ k))
    simp only [next,not_le.mpr ht,↓reduceIte] at g
    apply g.mono le_rfl
    simp only [width,CPU.load_width,size,Job.size,saved_cons,Frame.size]
    rw [show saved [] = 0 from rfl]
    omega
  | succ j ih =>
    have he : i+1+j = Nat.log P.param.ρ k := by omega
    have hq := (Nat.le_log_iff_pow_le hr hk).mp (by omega : i+1 ≤ Nat.log P.param.ρ k)
    have g := Trip.single (next P) width (.scale D n t k x v i (P.param.ρ^i))
    simp only [next,hq,↓reduceIte,← pow_succ] at g
    apply (g.join (ih (i+1) he)).mono
    · omega
    · simp only [width]; omega

private def extentMax (L : List Row) := L.foldr (fun r b => max (radius r) b) 0

private theorem bounds_spec (L : List Row) (n t k : ℕ) (x v : ℝ) (hx : 0 ≤ x) :
    Trip (next P) width (.bounds D L n t k x v)
      (.bounds D [] n t (k+L.length) (max x (extentMax L)) (v+(L.map Row.outside).sum))
      L.length (8+5*(D.data.length+L.length)) := by
  induction L generalizing k x v with
  | nil =>
    simp only [extentMax,List.foldr_nil,max_eq_left hx,List.map_nil,List.sum_nil,add_zero,
      List.length_nil]
    exact Trip.refl ..
  | cons r L ih =>
    have h := ih (k+1) (max x (radius r)) (v+r.outside) (hx.trans (le_max_left _ _))
    rw [show extentMax (r::L) = max (radius r) (extentMax L) from rfl,← max_assoc,
      List.map_cons,List.sum_cons,← add_assoc,List.length_cons,show k+(L.length+1) = k+1+L.length by omega]
    apply (Trip.before _ h).mono
    · omega
    · simp only [width,List.length_cons]; omega

theorem initialize_spec (L : List Row) :
    Trip (next P) width (.ready [] (Block.ofList L) L.length (group L).2)
      (.live (CPU.load (tick P (beginAt L)))) (2*L.length+3) (24+10*L.length) := by
  let D := Block.ofList L
  let n := L.length
  let t := (group L).2
  let k := D.data.length
  have hk : k ≤ n := group_length_le L
  have he : 1+extentMax D.data = D.bound := by simp only [extentMax,radius_eq,Block.bound]
  have h := bounds_spec P D D.data n t 0 0 0 le_rfl
  have h0 : 0 ≤ extentMax D.data := by
    suffices ∀ U, 0 ≤ extentMax U from this _
    intro U
    induction U with
    | nil => exact le_rfl
    | cons r U ih => exact ih.trans (le_max_right (radius r) _)
  rw [zero_add,max_eq_right h0,zero_add] at h
  have hp := Trip.before (ready [] D n t) h
  let v := (D.data.map Row.outside).sum
  have hstart : tick P (beginAt L) =
      if k = 0 then halt ⟨(0,0),1+6*n+t,5*(n+1)⟩ else
      (.enter (Nat.log P.param.ρ k) D (Cell.save (Trapezoid.square D.bound)) k 0
        (point D.bound D.bound,v),[.root (1+6*n+t) (5*(n+1))]) := by
    rw [beginAt,tick]
    rfl
  rw [hstart]
  have g := Trip.single (next P) width (.bounds D [] n t k (extentMax D.data) v)
  by_cases hz : k = 0
  · rw [ite_eq_left hz]
    simp only [next,hz,↓reduceIte] at g
    have eq : k = 0 := hz
    change D.data.length = 0 at eq
    rw [eq] at hp
    apply (hp.join g).mono
    · omega
    · simp only [width,CPU.load_width,size,halt,Job.size,List.length_nil,eq]
      rw [show saved [] = 0 from rfl]
      omega
  · rw [ite_eq_right hz]
    simp only [next,hz,↓reduceIte,he] at g
    have hs := scale_spec P D n t k D.bound v hz 0 (Nat.log P.param.ρ k) (zero_add _)
    rw [pow_zero] at hs
    apply ((hp.join g).join hs).mono
    · have hlog := Nat.log_le_self P.param.ρ k
      unfold k n at *
      omega
    · simp only [width,List.length_nil]
      unfold k n at hk
      omega

end
end Lumii.PlaneCut.Control.Boot
