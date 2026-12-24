import Lumii.Localize.Streaming
import Lumii.Driver.NormalizeMatching

/-!
Rotate and scale the raw clouds without changing their labels. The path
and its space certificate are for the normalized controller. Read back the
partner lane unchanged and rescale only the translation in the header.
-/

open Lumii.SphereChart Lumii.Driver Lumii.Driver.Consensus
open Lumii.Driver.Addressed Lumii.Driver.Addressed.Primitive
open Flat.Exchange
namespace Lumii.Localize.Implicit.Addressed.Flow
noncomputable section
open scoped Classical

/-- Raw matching with a supplied isometry and positive tolerance. The extra
`n + 1` terms account for an external wrapper in structural units; the
normalization and final rescaling are not steps of a compiled raw controller. -/
theorem raw_streaming_search :
    ∃ (P : Flat.ROM) (A C : ℕ), 0 < A ∧ 0 < C ∧
      ∀ (n : ℕ) (R : Matrix3) (τ : ℝ) (p q : Fin n → Space),
        Isometry (act R) → 0 < τ →
        (∀ i j, i ≠ j → 2 * τ < dist (p i) (p j)) →
        (∀ i j, i ≠ j → 2 * τ < dist (q i) (q j)) →
        let u := fun i => τ⁻¹ • act R (p i)
        let v := fun i => τ⁻¹ • q i
        ∃ B : Fin n → Space,
          (∀ i k, B i k ≤ v i k ∧ v i k ≤ B i k + 1) ∧
          (∀ i j k, B i k < B j k → B i k + 1 < B j k) ∧ Function.Injective B ∧
          (∀ k, (ordered (fun i => v i k) (List.finRange n)).map (fun i => (i,B i k)) =
            greedy (fun i => v i k) (List.finRange n)) ∧
          ∃ z : Winner 3,
          let t := τ • z.1
          let J := contacts u v z.1
          let f := partner u v z.1
          RawMatchingAt R τ p q t J ∧ z.2 = (J.card:ℝ) ∧
          (∀ w K, RawMatchingAt R τ p q w K → K.card ≤ J.card) ∧
          (∀ i, (f i = 0 ↔ ∀ j, (i,j) ∉ J) ∧
            ∀ j, f i = (j.val:ℝ) + 1 ↔ (i,j) ∈ J) ∧
          ∀ x : Store (A*(n+1)), ∃ y e k d s,
            let L := List.finRange 3
            let a := State.run [.enter L (tables B [] L) (initial n)] (0,-1) x
            Path P u v a (.halt y) e k d s 4 ∧
            Fits P u v a (.halt y) e k d s 4 (5*s + 8*(A*(n+1)) + 2) ∧
            readback y = reportOut u v z ∧
            (readback y).left = (List.finRange n).map f ∧
            (τ • (decodeWinner (readback y)).1, (decodeWinner (readback y)).2) =
              (t,(J.card:ℝ)) ∧
            d ≤ 128*n^2 + 16*(n+1) ∧
            sorting n + work B [] L + e + k + d + (n+1) ≤ C * budget u v ∧
            n + 1 + slots (tables B [] L) + peak B [] L + (5*s + 8*(A*(n+1)) + 2) +
              4*(A*(n+1)) + 25 + (n+1) ≤ C*(n+1) := by
  obtain ⟨P,A,C,hA,hC,hs⟩ := streaming_search
  refine ⟨P,A,C+1,hA,Nat.lt_succ_of_le hC.le,?_⟩
  intro n R τ p q hR hτ hp hq u v
  have scaled (w : Fin n → Space) (hw : ∀ i j, i ≠ j → 2 * τ < dist (w i) (w j)) :
      Separated (fun i => τ⁻¹ • w i) := by
    intro i j hij
    rw [dist_smul₀, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hτ), lt_inv_mul_iff₀ hτ, mul_comm]
    exact hw i j hij
  have hu : Separated u := scaled (fun i => act R (p i)) (by
    intro i j hij
    rw [hR.dist_eq]
    exact hp i j hij)
  have hv : Separated v := scaled q hq
  obtain ⟨B,hc,hg,hi,ho,z,hm,hz,hopt,hf,run⟩ := hs u v hu hv
  refine ⟨B,hc,hg,hi,ho,z,?_,hz,?_,hf,fun x => ?_⟩
  · rw [raw_matching_iff R hτ, inv_smul_smul₀ hτ.ne']
    exact hm
  · intro w K hw
    exact hopt.2 _ K ((raw_matching_iff R hτ p q w K).mp hw)
  obtain ⟨y,e,k,d,s,path,fits,hread,hdecode,hd,hwork,hspace⟩ := run x
  refine ⟨y,e,k,d,s,path,fits,hread,?_,?_,hd,?_,?_⟩
  · rw [hread]
    rfl
  · rw [hdecode,hz]
  · have hbase : (n+1)^2 ≤ budget u v :=
      (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans (Nat.le_add_right _ _)
    have hlinear : n+1 ≤ (n+1)^2 :=
      (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans_eq (pow_two (n+1)).symm
    rw [Nat.add_mul, Nat.one_mul]
    exact Nat.add_le_add hwork (hlinear.trans hbase)
  · rw [Nat.add_mul, Nat.one_mul]
    exact Nat.add_le_add_right hspace _

end
end Lumii.Localize.Implicit.Addressed.Flow
