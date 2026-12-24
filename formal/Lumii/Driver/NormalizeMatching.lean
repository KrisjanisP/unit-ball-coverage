import Lumii.Driver.Unpaired
import Lumii.Driver.Composition

/-!
Unpaired matching with a supplied isometry and positive tolerance. Scaling
both clouds and the translation preserves each feasible set of label pairs.
Only the translation needs to be rescaled after the unit solver returns.
-/

open Lumii.SphereChart Lumii.PlaneCut.Ram Lumii.PlaneCut.Ram.Scan Lumii.PlaneCut.Ram.Rewrite

namespace Lumii.Driver.Consensus
noncomputable section

variable {n : ℕ} {τ : ℝ}

def RawMatchingAt (R : Matrix3) (τ : ℝ) (p q : Fin n → Space) (t : Space)
    (J : Finset (Fin n × Fin n)) : Prop :=
  Set.InjOn Prod.fst (J : Set (Fin n × Fin n)) ∧ Set.InjOn Prod.snd (J : Set (Fin n × Fin n)) ∧
    ∀ e ∈ J, ‖act R (p e.1) + t - q e.2‖ ≤ τ

theorem raw_matching_iff (R : Matrix3) (hτ : 0 < τ) (p q : Fin n → Space) (t : Space)
    (J : Finset (Fin n × Fin n)) :
    RawMatchingAt R τ p q t J ↔
      MatchingAt (fun i => τ⁻¹ • act R (p i)) (fun i => τ⁻¹ • q i) (τ⁻¹ • t) J := by
  simp only [RawMatchingAt, MatchingAt, ← smul_add, ← smul_sub, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hτ), inv_mul_le_iff₀ hτ, mul_one]

private theorem separated_scaled (hτ : 0 < τ) (p : Fin n → Space)
    (hp : ∀ i j, i ≠ j → 2 * τ < dist (p i) (p j)) : Separated (fun i => τ⁻¹ • p i) := by
  intro i j hij
  rw [dist_smul₀, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hτ), lt_inv_mul_iff₀ hτ, mul_comm]
  exact hp i j hij

private structure RawClouds where
  n : ℕ
  R : Matrix3
  τ : ℝ
  p : Fin n → Space
  q : Fin n → Space

/-- Rotate and scale the rows, then leave the tolerance under the length word. -/
private theorem normalize_rows :
    ∃ (E : Part) (c : ℕ), ∀ (n : ℕ) (R : Matrix3) (τ : ℝ) (p q : Fin n → Space),
      E.Runs (start (R,τ) (fun i => (p i,q i)))
        (start τ (fun i => (τ⁻¹ • act R (p i),τ⁻¹ • q i))) (c * (n + 1)) (c * (n + 1)) := by
  let a (x : RawClouds) := (x.R,x.τ)
  let b (x : RawClouds) (i : Fin x.n) := (x.p i,x.q i)
  let d (x : RawClouds) (i : Fin x.n) := (x.τ⁻¹ • act x.R (x.p i),x.τ⁻¹ • x.q i)
  have i := Circuit.refl (fun u : Σ x : RawClouds, Fin x.n => (a u.1,b u.1 u.2))
  have scale := i.fst.snd.inv
  have rewriteRows := Driver.convert (n := RawClouds.n) (a := a) (b := b) (c := d)
    ((scale.smul (act_circuit i.fst.fst i.snd.fst)).pair (scale.smul i.snd.snd))
  have keep := (Circuit.refl a).snd.compute (tape (order RawClouds.n) d) 1
  obtain ⟨E,c,hE⟩ := rewriteRows.seq
    (Flow.congr keep (by simp [len,order]) (fun _ _ => rfl) (fun _ _ => rfl))
  refine ⟨E,c,fun n R τ p q => ?_⟩
  simpa only [layout,frame,start,order,tape,List.length_map,List.length_finRange,
    List.append_nil,a,b,d,pow_one,List.length_nil,Nat.add_zero] using hE ⟨n,R,τ,p,q⟩ []

/-- The matrix and tolerance are input words, not parameters of the machine.
The partner tape retains the original labels of both clouds. -/
theorem raw_unpaired_machine :
    ∃ (M : Machine) (C : ℕ), 0 < C ∧
      ∀ (n : ℕ) (R : Matrix3) (τ : ℝ) (p q : Fin n → Space),
        Isometry (act R) → 0 < τ →
        (∀ i j, i ≠ j → 2 * τ < dist (p i) (p j)) →
        (∀ i j, i ≠ j → 2 * τ < dist (q i) (q j)) →
        ∃ (t : Space) (J : Finset (Fin n × Fin n)) (f : Fin n → ℝ),
          RawMatchingAt R τ p q t J ∧ (∀ y K, RawMatchingAt R τ p q y K → K.card ≤ J.card) ∧
          (∀ i, (f i = 0 ↔ ∀ j, (i,j) ∉ J) ∧ ∀ j, f i = (j.val:ℝ) + 1 ↔ (i,j) ∈ J) ∧
          RunsOn M (start (R,τ) (fun i => (p i,q i)))
            ⟨words (t,(J.card:ℝ)),(List.finRange n).map f,[],[]⟩
            (C * (n + 1)^4) (C * (n + 1)) := by
  obtain ⟨E,c,hE⟩ := normalize_rows
  obtain ⟨P,k,_,hP⟩ := unpaired_machine
  have i := Circuit.refl (fun u : Space × ℝ × ℝ => (u,(),(),()))
  obtain ⟨A,hA⟩ := ports_run (((i.fst.snd.snd.smul i.fst.fst).pair i.fst.snd.fst).pair i.snd)
  refine ⟨close ((E.seq (call P)).seq A),c + k + A.size + 32,by omega,?_⟩
  intro n R τ p q hR hτ hp hq
  have sep := separated_scaled hτ (fun i => act R (p i)) (by
    intro i j hij
    rw [hR.dist_eq]
    exact hp i j hij)
  obtain ⟨y,J,f,feas,opt,codes,run⟩ := hP n _ _ sep (separated_scaled hτ q hq)
  refine ⟨τ • y,J,f,?_,fun t K ht => opt.2 _ K ((raw_matching_iff R hτ p q t K).mp ht),codes,?_⟩
  · rw [raw_matching_iff R hτ, inv_smul_smul₀ hτ.ne']
    exact feas
  have first := hE n R τ p q
  have mid := run.relocate [τ]
  have last := hA (y,(J.card:ℝ),τ) ⟨[],(List.finRange n).map f,[],[]⟩
  simp only [start,ports,Quad.join,words_prod,words_unit,words_real,List.append_assoc,
    List.append_nil,List.nil_append,List.cons_append,List.length_cons,List.length_nil]
    at first mid last
  apply close_run
  refine ((first.join mid).join last).mono ?_ ?_
  · have hpow : n + 1 ≤ (n + 1)^4 := Nat.le_pow (by decide)
    have hc := Nat.mul_le_mul_left c hpow
    have ha := Nat.le_mul_of_pos_right A.size (show 0 < (n + 1)^4 by omega)
    simp only [Nat.add_mul]
    omega
  · simp only [Quad.size,List.length_append,words_length,width_vec,List.length_cons,
      List.length_nil,List.length_map,List.length_finRange,Nat.add_mul,Nat.mul_add,Nat.mul_one]
    omega

end
end Lumii.Driver.Consensus
