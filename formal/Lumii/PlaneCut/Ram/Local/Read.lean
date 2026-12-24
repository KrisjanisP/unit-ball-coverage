import Lumii.PlaneCut.Ram.Local.Series
import Lumii.PlaneCut.Ram.Local.Part
import Lumii.PlaneCut.Ram.Dfs.AfterPad

/-!
Read the saved registers and key triples on a path of a fixed-width
transaction. The data prefix is read in reverse stack order.
-/

open Lumii.SphereChart

namespace Lumii.PlaneCut.Ram.Local
noncomputable section
open Generator Filter Input Rewrite Direct Pad

structure Request where
  X : List Key
  k : ℕ
  n : ℕ
  c : Cell
  d : ℝ
  b : ℝ
  r : Answer

def Request.start (ρ : ℕ) (u : Request) : Stacks :=
  ⟨(u.X.length:ℝ)::(u.k:ℝ)::Dfs.saved ρ u.n u.c u.d u.b u.r,flatten key3 u.X,[],[]⟩

abbrev Fixed (m : ℕ) := {u : Request // u.X.length = m}

def source (ρ m : ℕ) := transaction (fun u : Fixed m => Request.start ρ u.val) 20 (3*m)

private theorem point_of_coords {E : Env} {p : Path E} {v : E.Dom → Plane}
    (hx : Number p (fun u => v u 0)) (hy : Number p (fun u => v u 1)) : Point p v := by
  intro i
  fin_cases i
  · exact hx
  · exact hy

private theorem side_arc (s : Side) (u : Bool) (hz : Conflict.sign s ≠ 0)
    (hu : Conflict.sign s = 1 ↔ u = true) :
    s = .arc (point (Conflict.centre s 0) (Conflict.centre s 1),Conflict.rad s) u := by
  cases s with
  | flat y => exact (hz rfl).elim
  | arc k v =>
    have hv : u = v := by
      cases u <;> cases v <;> norm_num [Conflict.sign] at hu <;> rfl
    subst v
    exact congrArg (fun a => Side.arc a u)
      (Prod.ext ((plane_eq_iff _ _).mpr ⟨rfl,rfl⟩) rfl)

private theorem bound_of_words {E : Env} {p : Path E} {s : E.Dom → Side}
    (ht : Number p (fun u => Conflict.sign (s u)))
    (hx : Number p (fun u => Conflict.centre (s u) 0))
    (hy : Number p (fun u => Conflict.centre (s u) 1))
    (hr : Number p (fun u => Conflict.rad (s u))) : Bound p s := by
  rcases ht.eq (Number.zero p) with hz|hz
  · refine Or.inl ⟨_,hy,hz.mono fun u h => ?_⟩
    cases hs : s u with
    | flat y => rfl
    | arc k v => cases v <;> norm_num [hs,Conflict.sign] at h
  · let k : E.Dom → Key := fun u =>
      (point (Conflict.centre (s u) 0) (Conflict.centre (s u) 1),Conflict.rad (s u))
    have hk : Site p k := ⟨point_of_coords hx hy,hr⟩
    apply Or.inr
    rcases ht.eq (Number.one p) with ho|ho
    · refine ⟨k,true,hk,?_⟩
      filter_upwards [hz,ho] with u h0 h1
      exact side_arc _ _ h0 (by simp [h1])
    · refine ⟨k,false,hk,?_⟩
      filter_upwards [hz,ho] with u h0 h1
      exact side_arc _ _ h0 (by simp [h1])

private theorem flatten_getElem? {α : Type} (f : α → Fin 3 → ℝ)
    (L : List α) (i : ℕ) (h : i < L.length) (j : Fin 3) :
    (flatten f L)[3*i+j.val]? = some (f L[i] j) := by
  induction L generalizing i with
  | nil => simp at h
  | cons a L ih =>
    change (List.ofFn (f a) ++ flatten f L)[3*i+j.val]? = _
    cases i with
    | zero =>
      rw [List.getElem?_append_left (by
        simpa only [Nat.mul_zero,zero_add,List.length_ofFn] using j.isLt)]
      fin_cases j <;> rfl
    | succ i =>
      rw [List.getElem?_append_right (by simp only [List.length_ofFn]; omega)]
      simp only [List.length_ofFn,List.getElem_cons_succ]
      rw [show 3 * (i+1) + j.val - 3 = 3*i+j.val by omega]
      exact ih i (by simpa using h)

private def siteAt {m : ℕ} (u : Fixed m) (i : Fin m) : Key :=
  u.val.X[i.val]'(by rw [u.property]; exact i.isLt)

private theorem site_word {ρ m : ℕ} (p : Path (source ρ m)) (i : Fin m) (j : Fin 3) :
    Number p (fun u => key3 (siteAt u i) j) := by
  have hi := i.isLt
  have hj := j.isLt
  let a : Fin (source ρ m).n := ⟨20+3*i.val+j.val,by
    change 20+3*i.val+j.val < 20+3*m+0+0
    omega⟩
  refine (Number.load p a).congr (Eventually.of_forall fun u => ?_)
  let D := (Request.start ρ u.val).data.reverse
  change (D ++ flatten key3 u.val.X)[20+3*i.val+j.val]?.getD 0 = _
  have hD : D.length = 20 := by
    simp [D,Request.start,Dfs.saved,Dfs.ans]
  rw [List.getElem?_append_right (by rw [hD]; omega),hD,
    show 20+3*i.val+j.val-20 = 3*i.val+j.val by omega,
    flatten_getElem? key3 u.val.X i.val (by rw [u.property]; exact hi) j]
  rfl

private theorem sites {ρ m : ℕ} (p : Path (source ρ m)) :
    Series p (Site p) (fun u => u.val.X) := by
  refine (Series.ofFn siteAt (fun i => ?_)).congr (Eventually.of_forall fun u => ?_)
  · exact ⟨point_of_coords (site_word p i 0) (site_word p i 1),site_word p i 2⟩
  · apply List.ext_getElem
    · simp [u.property]
    · intro j _ _
      simp [siteAt]

private theorem header_number {ρ m : ℕ} (p : Path (source ρ m)) (j : Fin 20) :
    Number p (fun u => (source ρ m).read u ⟨j.val,by
      change j.val < 20+3*m+0+0
      exact j.isLt.trans_le (by omega)⟩) := Number.load p _

private theorem cell_region {ρ m : ℕ} (p : Path (source ρ m)) :
    Region p (fun u => u.val.c.expand) := by
  exact ⟨header_number p 17,header_number p 16,
    bound_of_words (header_number p 15) (header_number p 14)
      (header_number p 13) (header_number p 12),
    bound_of_words (header_number p 11) (header_number p 10)
      (header_number p 9) (header_number p 8)⟩

theorem decoded {ρ m : ℕ} (p : Path (source ρ m)) :
    Series p (Site p) (fun u => u.val.X) ∧ Region p (fun u => u.val.c.expand) ∧
      Number p (fun u => (u.val.k:ℝ)) ∧ Number p (fun u => (u.val.n:ℝ)) ∧
      Number p (fun u => u.val.d) ∧ Number p (fun u => u.val.b) ∧
      Point p (fun u => u.val.r.1) ∧ Number p (fun u => u.val.r.2) := by
  exact ⟨sites p,cell_region p,header_number p 18,header_number p 7,
    header_number p 6,header_number p 5,
    point_of_coords (header_number p 2) (header_number p 1),header_number p 0⟩

end
end Lumii.PlaneCut.Ram.Local
