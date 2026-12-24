import Lumii.PlaneCut.Ram.Unroll.Branch
import Lumii.PlaneCut.Ram.Unroll.Words
import Lumii.PlaneCut.Ram.Local.Read

/-!
Load the saved header and site triples as syntax. The two side tags are
decoded by branches so that the resulting frames also remain syntax.
-/

open Lumii.SphereChart

namespace Lumii.PlaneCut.Ram.Unroll

abbrev width (m : ℕ) := 20 + 3*m + 0 + 0

def header (m : ℕ) (j : Fin 20) : Expr (width m) :=
  .load ⟨j.val, j.isLt.trans_le (by unfold width; omega)⟩

private def siteWord {m : ℕ} (i : Fin m) (j : Fin 3) : Fin (width m) :=
  ⟨20 + 3*i.val + j.val, by
    have hi := i.isLt
    have hj := j.isLt
    unfold width
    omega⟩

private def siteAt {m : ℕ} (i : Fin m) : Site (width m) :=
  ⟨.load (siteWord i 0), .load (siteWord i 1), .load (siteWord i 2)⟩

def sites (m : ℕ) : List (Site (width m)) := List.ofFn siteAt

private def readBound {n : ℕ} (tag : Expr n) (k : Site n) : Branch n (Bound n) :=
  .test (eqE tag .zero) (.ret (.flat k.y))
    (.test (eqE tag .one) (.ret (.arc k true)) (.ret (.arc k false)))

def readFrame (m : ℕ) : Branch (width m) (Frame (width m)) :=
  (readBound (header m 15) ⟨header m 14, header m 13, header m 12⟩).bind fun bottom =>
    (readBound (header m 11) ⟨header m 10, header m 9, header m 8⟩).bind fun top =>
      .ret ⟨header m 17, header m 16, bottom, top⟩

private theorem flatten_getElem? {α : Type} (f : α → Fin 3 → ℝ)
    (L : List α) (i : ℕ) (h : i < L.length) (j : Fin 3) :
    (flatten f L)[3*i+j.val]? = some (f L[i] j) := by
  induction L generalizing i with
  | nil => simp at h
  | cons a L ih =>
    change (List.ofFn (f a) ++ flatten f L)[3*i+j.val]? = _
    cases i with
    | zero =>
      simp only [Nat.mul_zero, zero_add]
      rw [List.getElem?_append_left (by simpa only [List.length_ofFn] using j.isLt),
        List.getElem?_ofFn, dite_eq_left j.isLt]
      rfl
    | succ i =>
      rw [List.getElem?_append_right (by simp only [List.length_ofFn]; omega)]
      simp only [List.length_ofFn, List.getElem_cons_succ]
      rw [show 3*(i+1)+j.val-3 = 3*i+j.val by omega]
      exact ih i (by simpa using h)

private theorem read_siteWord (ρ : ℕ) {m : ℕ} (u : Local.Fixed m) (i : Fin m)
    (h : i.val < u.val.X.length) (j : Fin 3) :
    (Local.source ρ m).read u (siteWord i j) = Pad.key3 (u.val.X[i.val]'h) j := by
  let D := (Local.Request.start ρ u.val).data.reverse
  change (D ++ flatten Pad.key3 u.val.X)[20+3*i.val+j.val]?.getD 0 = _
  have hD : D.length = 20 := by
    simp [D, Local.Request.start, Dfs.saved, Dfs.ans]
  rw [List.getElem?_append_right (by rw [hD]; omega), hD,
    show 20+3*i.val+j.val-20 = 3*i.val+j.val by omega,
    flatten_getElem? Pad.key3 u.val.X i.val h j]
  rfl

theorem sites_correct (ρ : ℕ) {m : ℕ} (u : Local.Fixed m) :
    (sites m).map (fun k => k.val ((Local.source ρ m).read u)) = u.val.X := by
  rw [sites, List.map_ofFn]
  apply List.ext_getElem
  · simp [u.property]
  · intro j hj h
    rw [List.getElem_ofFn]
    let i : Fin m := ⟨j, by rwa [← u.property]⟩
    change (siteAt i).val ((Local.source ρ m).read u) = u.val.X[j]
    simp only [siteAt, Site.val, Expr.val, read_siteWord ρ u i h]
    exact Prod.ext ((Direct.plane_eq_iff _ _).mpr ⟨rfl, rfl⟩) rfl

private theorem readBound_correct {n : ℕ} (tag : Expr n) (k : Site n)
    (v : Fin n → ℝ) (s : Side)
    (ht : tag.val v = Conflict.sign s) (hx : k.x.val v = Conflict.centre s 0)
    (hy : k.y.val v = Conflict.centre s 1) (hr : k.r.val v = Conflict.rad s) :
    ((readBound tag k).eval v).val v = s := by
  cases s with
  | flat y =>
    have hy' : k.y.val v = y := hy
    simp [readBound, ht, Conflict.sign, Expr.val, Bound.val, hy']
  | arc a upper =>
    have hk : k.val v = a := Prod.ext ((Direct.plane_eq_iff _ _).mpr ⟨hx, hy⟩) hr
    cases upper <;> norm_num [readBound, ht, Conflict.sign, Expr.val, Bound.val, hk]

theorem readFrame_correct (ρ : ℕ) {m : ℕ} (u : Local.Fixed m) :
    let v := (Local.source ρ m).read u
    ((readFrame m).eval v).Rep v u.val.c.expand := by
  let v : Fin (width m) → ℝ := (Local.source ρ m).read u
  change ((readFrame m).eval v).Rep v u.val.c.expand
  simp only [readFrame, Branch.eval_bind, Branch.eval_ret]
  exact ⟨rfl, rfl, readBound_correct _ _ _ _ rfl rfl rfl rfl,
    readBound_correct _ _ _ _ rfl rfl rfl rfl⟩

theorem header_correct (ρ : ℕ) {m : ℕ} (u : Local.Fixed m) :
    let v := (Local.source ρ m).read u
    (header m 18).val v = (u.val.k : ℝ) ∧
    (header m 7).val v = (u.val.n : ℝ) ∧
    (header m 6).val v = u.val.d ∧
    (header m 5).val v = u.val.b ∧
    (header m 2).val v = u.val.r.1 0 ∧
    (header m 1).val v = u.val.r.1 1 ∧
    (header m 0).val v = u.val.r.2 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end Lumii.PlaneCut.Ram.Unroll
