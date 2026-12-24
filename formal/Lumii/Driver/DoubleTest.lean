import Lumii.Driver.Encoding

/-! Test both rational sites against the returned centre, without asking
the placement solver for any label or score. -/

open Lumii.Reduction

namespace Lumii.Driver
noncomputable section

theorem double_test {D : ℕ} (hd : 2 ≤ D) {X : Type} {n : X → ℕ}
    (p : (x : X) → Fin (n x) → Fin D → ℤ) (y : X → Vec D) :
    Circuit (fun t : Σ x, Fin (n x) => ((y t.1, (Lens.height (p t.1):ℝ)), points (p t.1) t.2))
      (fun t => decide (t.2 ∈ Lens.doubles (Lens.targets hd (Lens.height (p t.1)) (p t.1)) (y t.1))) := by
  let view : (Σ x, Fin (n x)) → (Vec D × ℝ) × Vec D :=
    fun t => ((y t.1, (Lens.height (p t.1) : ℝ)), points (p t.1) t.2)
  let arg : (Σ x, Fin (n x)) → ℕ × (Fin D → ℤ) :=
    fun t => (Lens.height (p t.1), p t.1 t.2)
  have hv := Circuit.refl view
  have hy : Circuit view (fun t => y t.1) := hv.fst.fst
  have hproj : Circuit view (fun t => (((arg t).1 : ℝ), Lens.vec (arg t).2)) :=
    hv.fst.snd.pair hv.snd
  have hfalse : Circuit view (fun t => Lens.targets hd (Lens.height (p t.1)) (p t.1) (t.2, false)) :=
    hproj.trans ((Circuit.lensSite hd false).pull arg)
  have htrue : Circuit view (fun t => Lens.targets hd (Lens.height (p t.1)) (p t.1) (t.2, true)) :=
    hproj.trans ((Circuit.lensSite hd true).pull arg)
  have hboth : Test view (fun t =>
      t.2 ∈ Lens.doubles (Lens.targets hd (Lens.height (p t.1)) (p t.1)) (y t.1)) :=
    (((hy.dist hfalse).le (Circuit.one view)).and
      ((hy.dist htrue).le (Circuit.one view))).congr fun t => by
        simp only [Lens.doubles, Finset.mem_filter, Finset.mem_univ, true_and, Bool.forall_bool]
  exact hboth.decide

theorem double_spec {D n : ℕ} (hd : 2 ≤ D) (p : Fin n → Fin D → ℤ)
    (hin : Function.Injective p) (y : Vec D)
    (hy : ∀ z, (covered (encoded hd p) z).length ≤ (covered (encoded hd p) y).length) :
    let J := Lens.doubles (Lens.targets hd (Lens.height p) p) y
    J.card = Lens.incidence p ∧ Lens.coplanar p J := by
  intro J
  obtain ⟨_, _, ⟨x, hx⟩, hub, hrec⟩ := Lens.rational_encoding hd p hin
  have hopt : Lens.hits (Lens.targets hd (Lens.height p) p) y =
      Fintype.card (Fin n) + Lens.incidence p := by
    apply le_antisymm (hub y)
    rw [← hx, ← encoded_count hd p x, ← encoded_count hd p y]
    exact hy x
  obtain ⟨hcard, hcop, _⟩ := hrec y hopt
  exact ⟨hcard, hcop⟩

end
end Lumii.Driver
