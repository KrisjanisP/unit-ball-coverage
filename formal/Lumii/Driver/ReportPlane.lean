import Lumii.Driver.Certificate

/-! Count all zero residuals and emit their original labels. The flag
reports whether the count reaches the degeneracy threshold. -/

open Lumii.PlaneCut.Ram Lumii.Reduction Lumii.Lens.Elimination
open scoped Classical InnerProductSpace

namespace Lumii.Driver
noncomputable section

theorem report_plane (D : ℕ) :
    ∃ (A : Part) (C : ℕ), ∀ (n : ℕ) (p : Fin n → Fin D → ℤ) (u : Equation D),
      let I := incident p u
      A.Runs (start u (points p)) (certificate u I (decide (D + 1 ≤ I.card)))
        (C * (n + 1)) (C * (n + 1)) := by
  let X := Σ n : ℕ, (Fin n → Fin D → ℤ) × Equation D
  let m (x : X) : ℕ := x.1
  let p (x : X) : Fin (m x) → Fin D → ℤ := x.2.1
  let u (x : X) : Equation D := x.2.2
  let pts (x : X) : Fin (m x) → Vec D := points (p x)
  let inc (x : X) : Finset (Fin (m x)) := incident (p x) (u x)
  have hmem : Test (fun t : Σ x : X, Fin (m x) => (u t.1, pts t.1 t.2))
      (fun t => t.2 ∈ inc t.1) := by
    have r := Circuit.refl (fun t : Σ x : X, Fin (m x) => (u t.1, pts t.1 t.2))
    exact ((r.fst.fst.inner r.snd).eq r.fst.snd).congr fun t => by
      simp [inc, pts, incident, points, Lens.vec, PiLp.inner_apply, mul_comm]
  have hcount : Computes 1 u (tape (order m) pts) (fun x => ((inc x).card : ℝ)) := by
    refine (total (order m) (order_all m) (fun x i => if i ∈ inc x then (1 : ℝ) else 0)
      (hmem.cond (Circuit.one _) (Circuit.zero _))).congr fun x => ?_
    rw [← Finset.sum_filter]
    trans ∑ _i ∈ inc x, (1 : ℝ)
    · congr 1
      ext i
      simp
    · rw [Finset.sum_const, nsmul_eq_mul, mul_one]
  let head (x : X) : Vec D × ℝ × ℝ × Bool :=
    ((u x).1, (u x).2, ((inc x).card : ℝ), decide (D + 1 ≤ (inc x).card))
  have hhead : Computes 1 u (tape (order m) pts) head := by
    let v (x : X) := (u x, ((inc x).card : ℝ))
    have j := Circuit.refl v
    have hflag : Test v (fun x => D + 1 ≤ (inc x).card) :=
      ((Circuit.natConst v (D + 1)).le j.snd).congr fun _ => Nat.cast_le
    exact hcount.after (j.fst.fst.pair (j.fst.snd.pair (j.snd.pair hflag.decide)))
  have hlabels : Flow 1 m (layout head (tape (order m) pts))
      (fun x s => ⟨words (head x) ++ s, indices (fun i => decide (i ∈ inc x)), [], []⟩) := by
    have k := Circuit.refl (fun t : Σ x : X, Fin (m x) => (head t.1, pts t.1 t.2))
    exact labels head pts (fun x i => decide (i ∈ inc x))
      (((k.fst.fst.pair k.fst.snd.fst).pair k.snd).check hmem).decide
  obtain ⟨A, C, h⟩ :=
    Flow.seq (Flow.congr hhead (by simp [len, order]) (fun _ _ => rfl) (fun _ _ => rfl)) hlabels
  refine ⟨A, C, fun n p₀ u₀ => ?_⟩
  simpa only [layout, frame, start, certificate, tape, order, head, m, p, u, pts, inc,
    List.length_map, List.length_finRange, List.append_nil, List.length_nil,
    pow_one, Nat.add_zero] using h ⟨n, p₀, u₀⟩ []

end
end Lumii.Driver
