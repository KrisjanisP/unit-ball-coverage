import Lumii.Driver.OrderedPlacement

/-! Concrete checks for the ordered weight script and its empty-input ROM. -/

namespace MaxCover.OrderedSpec

open Lumii Lumii.PlaneCut Lumii.PlaneCut.Ram.Scan Lumii.Reduction
open Lumii.Driver Lumii.Driver.Addressed.Primitive Lumii.WeightScript

private def emptyBank : Code ℕ Bool :=
  .bank (∅ : Finset Unit) (fun _ => .add (.var false) (.var true))
    (.bump (.var ()) (.seq (.offer 0) (.seq (.offer 1) .nop)))

/-- The missing wire contributes zero and its unused addition is not charged.
Only the bump and two offers cost anything. The offers tie at the incoming
offset, retaining an equal incumbent or choosing the first strict improvement. -/
theorem empty_bank_tie (w : Bool → ℝ) (b s : ℝ) (x : ℕ) :
    ScoreBound.offers emptyBank w b = [(0, b), (1, b)] ∧
      emptyBank.cost = 3 ∧
      emptyBank.run w b (x, b) = (x, b) ∧
      (s < b → emptyBank.run w b (x, s) = (0, b)) := by
  refine ⟨?_, ?_, ?_, fun h => ?_⟩
  · simp [emptyBank, ScoreBound.offers, Expr.eval]
  · simp [emptyBank, Code.cost, Expr.cost]
  · simp [emptyBank, Code.run, Expr.eval, best]
  · simp [emptyBank, Code.run, Expr.eval, best, h]

/-- Even with no sites the ROM returns a genuine offer, not the initial
incumbent. The evaluated list singles out the first zero-score offer. -/
theorem empty_unit_ball (D : ℕ) (hD : 2 ≤ D) :
    ∃ (p : Flat.ROM) (C : ℕ), 0 < C ∧
      ∀ a : Fin 0 → Vec D, ∃ Q : Code (Vec D) (Fin 0),
        ∀ w : Fin 0 → ℝ,
          let z := Q.run w 0 (0, -1)
          let S := ScoreBound.offers Q w 0
          S.length ≤ Q.cost ∧ Q.cost ≤ C ∧
          z.2 = 0 ∧ covered a z.1 = [] ∧
          Flat.Runs p (start () (fun i => (a i, w i)))
            (finish z.1 0 ([] : List (Fin 0))) (23 * C) C ∧
          S ≠ [] ∧ ∃ l r : List (Vec D × ℝ),
            S = l ++ (z.1, 0) :: r ∧
            (∀ q ∈ l, q.2 < 0) ∧ (∀ q ∈ r, q.2 ≤ 0) := by
  obtain ⟨p, C, hC, hp⟩ := Flat.ordered_unit_ball D hD
  refine ⟨p, C, hC, fun a => ?_⟩
  obtain ⟨Q, L, cL, cQ, hL, hQ⟩ := hp 0 a
  refine ⟨Q, ?_⟩
  intro w z S
  obtain ⟨he, _, hrun, l, r, x, g, hsplit, hz, hl, hr⟩ :=
    hQ w (fun i => Fin.elim0 i)
  have hs : z.2 = 0 := by simpa [weight] using he
  have hc : covered a z.1 = [] := by simp [covered]
  have hx : x = z.1 := (congrArg Prod.fst hz).symm
  have hg : g w = 0 := (congrArg Prod.snd hz).symm.trans hs
  let f := fun q : Vec D × ((Fin 0 → ℝ) →ₗ[ℝ] ℝ) => (q.1, q.2 w)
  have hS : S = l.map f ++ (z.1, 0) :: r.map f := by
    change ScoreBound.offers Q w 0 = _
    rw [hL w, hsplit]
    simp [f, hx, hg]
  refine ⟨?_, ?_, hs, hc, ?_, ?_, l.map f, r.map f, hS, ?_, ?_⟩
  · simpa [S, hL w] using cL
  · simpa using cQ
  · change Flat.Runs p (start () (fun i => (a i, w i)))
      (finish z.1 z.2 (covered a z.1)) _ _ at hrun
    simpa [hs, hc] using hrun
  · simp [hS]
  · intro q hq
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hq
    exact (hl u hu).trans_le hs.le
  · intro q hq
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hq
    exact (hr u hu).trans hs.le

end MaxCover.OrderedSpec
