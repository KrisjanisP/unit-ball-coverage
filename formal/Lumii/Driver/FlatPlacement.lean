import Lumii.Driver.FlatRun
import Lumii.Driver.GroupedRun

/-! Placement and matching guarantees for fixed flat instruction ROMs. -/

open Lumii.PlaneCut.Ram Lumii.PlaneCut.Ram.Scan Lumii.Reduction Lumii.ScoreBound

namespace Lumii.Driver.Addressed.Primitive.Flat
noncomputable section

theorem unit_ball (D : ℕ) (hD : 2 ≤ D) :
    ∃ (p : ROM) (C : ℕ), 0 < C ∧
      ∀ (n : ℕ) (a : Fin n → Vec D), ∃ x : Vec D,
        (∀ y, (covered a y).length ≤ (covered a x).length) ∧
          Flat.Runs p (start () a) (finish x ((covered a x).length:ℝ) (covered a x))
            (23 * (C * (n+1)^D)) (C * (n+1)) := by
  obtain ⟨p,C,hC,h⟩ := Primitive.unit_ball D hD
  refine ⟨flatten p,C,hC,fun n a => ?_⟩
  obtain ⟨x,hx,hr⟩ := h n a
  exact ⟨x,hx,flatten_runs hr⟩

theorem weighted_unit_ball (D : ℕ) (hD : 2 ≤ D) :
    ∃ (p : ROM) (C : ℕ), 0 < C ∧
      ∀ (n : ℕ) (a : Fin n → Vec D) (w : Fin n → ℝ), (∀ i, 0 ≤ w i) →
        ∃ x : Vec D, (∀ y, weight a w y ≤ weight a w x) ∧
          Flat.Runs p (start () (fun i => (a i,w i))) (finish x (weight a w x) (covered a x))
            (23 * (C * (n+1)^D)) (C * (n+1)) := by
  obtain ⟨M,C,hC,h⟩ := Lumii.Driver.weighted_unit_ball_machine D hD
  refine ⟨flatten (compile M),C,hC,fun n a w hw => ?_⟩
  obtain ⟨x,hx,hr⟩ := h n a w hw
  exact ⟨x,hx,Flat.compiled hr⟩

/-- The flat ROM returns the script-selected point even on ties. -/
theorem signed_ball (D : ℕ) (hD : 2 ≤ D) :
    ∃ (p : ROM) (C : ℕ), 0 < C ∧
      ∀ (n : ℕ) (a : Fin n → Vec D) (r : Fin n → ℝ) (s : Fin n → Bool),
        (∀ i, 0 ≤ r i) →
        ∃ (Q : WeightScript.Code (Vec D) (Fin n)) (F : Finset (Score (Fin n))),
          F.card ≤ Q.cost ∧ Q.cost ≤ C * (n + 1) ^ D ∧
          (∀ f ∈ F, ∃ g : (Fin n → ℝ) →ₗ[ℝ] ℝ, f = ⇑g) ∧
          ∀ (w : Fin n → ℝ), (∀ i, 0 ≤ w i) →
            let z := Q.run w 0 (0, -1)
            z.2 = balls a r s w z.1 ∧
            (∀ y, balls a r s w y ≤ z.2) ∧
            Flat.Runs p (start () (fun i => (a i, r i, s i, w i)))
              (finish z.1 z.2 ((List.finRange n).filter (hits a r s z.1)))
              (23 * (C * (n + 1) ^ D)) (C * (n + 1)) ∧
            (∀ f ∈ F, f w ≤ z.2) ∧ (∃ f ∈ F, f w = z.2) := by
  obtain ⟨p,C,hC,h⟩ := Primitive.signed_ball D hD
  refine ⟨flatten p,C,hC,fun n a r s hr => ?_⟩
  obtain ⟨Q,F,hF,hQ,hl,hsol⟩ := h n a r s hr
  refine ⟨Q,F,hF,hQ,hl,fun w hw => ?_⟩
  obtain ⟨he,hopt,hrun,hs⟩ := hsol w hw
  exact ⟨he,hopt,flatten_runs hrun,hs⟩

open Lumii.SphereChart Consensus

theorem translation :
    ∃ (p : ROM) (C : ℕ), 0 < C ∧
      ∀ (n : ℕ) (R : Matrix3) (a b : Fin n → Space) (r w : Fin n → ℝ),
        (∀ i, 0 ≤ r i) → (∀ i, 0 ≤ w i) →
        ∃ t : Space, (∀ y, score R a b r w y ≤ score R a b r w t) ∧
          Flat.Runs p (start R (fun i => (a i,b i,r i,w i)))
            (finish t (score R a b r w t) (inliers R a b r t))
            (23 * (C * (n+1)^3)) (C * (n+1)) := by
  obtain ⟨p,C,hC,h⟩ := Primitive.translation
  refine ⟨flatten p,C,hC,fun n R a b r w hr hw => ?_⟩
  obtain ⟨t,ht,hrun⟩ := h n R a b r w hr hw
  exact ⟨t,ht,flatten_runs hrun⟩

theorem raw_matching :
    ∃ (p : ROM) (C : ℕ), 0 < C ∧
      ∀ (n : ℕ) (R : Matrix3) (τ : ℝ) (a b : Fin n → Space),
        Isometry (Consensus.act R) → 0 < τ →
        (∀ i j, i ≠ j → 2 * τ < dist (a i) (a j)) →
        (∀ i j, i ≠ j → 2 * τ < dist (b i) (b j)) →
        ∃ (t : Space) (J : Finset (Fin n × Fin n)) (f : Fin n → ℝ),
          RawMatchingAt R τ a b t J ∧ (∀ y K, RawMatchingAt R τ a b y K → K.card ≤ J.card) ∧
          (∀ i, (f i = 0 ↔ ∀ j, (i,j) ∉ J) ∧ ∀ j, f i = (j.val:ℝ) + 1 ↔ (i,j) ∈ J) ∧
          Flat.Runs p (start (R,τ) (fun i => (a i,b i)))
            ⟨words (t,(J.card:ℝ)),(List.finRange n).map f,[],[]⟩
            (23 * (C * (n + 1)^4)) (C * (n + 1)) := by
  obtain ⟨p,C,hC,h⟩ := Primitive.raw_matching
  refine ⟨flatten p,C,hC,fun n R τ a b hR hτ ha hb => ?_⟩
  obtain ⟨t,J,f,feas,opt,codes,hrun⟩ := h n R τ a b hR hτ ha hb
  exact ⟨t,J,f,feas,opt,codes,flatten_runs hrun⟩

open Lumii.PlaneCut Lumii.PlaneCut.Ram.Rewrite

/-- One fixed ROM returns the same optimum point and score for every row order. -/
theorem grouped {I : Type} [Fintype I] (z : I → Plane) (r w v : I → ℝ)
    (hr : ∀ i, 0 < r i) (hw : ∀ i, 0 ≤ w i ∧ 0 ≤ v i) :
    let m := Fintype.card I
    let k := (Finset.univ.image (fun i => (z i,r i))).card
    let depth := fun x => ∑ i, if dist x (z i) < r i then w i
      else if dist x (z i) = r i then w i + v i else v i
    ∃ (x : Plane) (s : ℝ), s = depth x ∧ (∀ y, depth y ≤ s) ∧
      ∀ L : List Input.Row, L.Perm (Input.rows Finset.univ (fun i => (z i,r i)) w v) →
        Flat.Runs (flatten (compile (close (call Fast.solver))))
          ⟨[],rows L,[],[]⟩ ⟨words (x,s),[],[],[]⟩
          (23 * (Fast.factor * Fast.bill m + Dfs.clock * (k+1)^2 + 31))
          (Fast.words * (m+1) + 31) := by
  obtain ⟨x,s,he,hmax,h⟩ := Lumii.Driver.grouped_machine z r w v hr hw
  exact ⟨x,s,he,hmax,fun L hl => Flat.compiled (h L hl)⟩

end
end Lumii.Driver.Addressed.Primitive.Flat
