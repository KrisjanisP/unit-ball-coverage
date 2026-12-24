import Lumii.WeightScript
import Lumii.MachineCircles

/-! Group both weight fields of repeated rows and identify the exact
point and score chosen by the fixed planar machine. -/

open Lumii.SphereChart Lumii.PlaneCut

namespace Lumii.MachineCircles
open Ram

theorem answer_eq {ι : Type} [Fintype ι] (z : ι → Plane) (q w v : ι → ℝ)
    (hp : ∀ i, 0 < q i) (hn : ∀ i, 0 ≤ w i ∧ 0 ≤ v i) :
    answer z q w v = Stopped.indexed Finset.univ (fun i => (z i, q i)) w v := by
  have hl := List.Perm.refl (tape z q w v)
  have hsq (i : ι) : Real.sqrt (q i) ^ 2 = q i := Real.sq_sqrt (hp i).le
  have hb := Fast.block_spec Finset.univ z (fun i => Real.sqrt (q i)) w v hl
  simp only [hsq] at hb
  obtain ⟨hk, hw⟩ := hb
  have hpos : Positive (Fast.block (tape z q w v)).keys := by
    rw [hk]
    intro k h
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h
    exact hp i
  obtain ⟨t, _, ho, _⟩ := Fast.run (tape z q w v) hpos
  have hd := (deadline_spec z q w v hp hn hl).1
  let d := clock * (Fintype.card ι + 1)^2
  have he := (hd (max d t) (le_max_left d t)).symm.trans (ho _ (le_max_right d t))
  refine (Option.some.inj he).trans ?_
  have ha := (Stopped.program.root_spec hpos hw).1
  rw [hk] at ha
  exact ha

end Lumii.MachineCircles

namespace Lumii.WeightScript
noncomputable section

variable {X : Type*} {ι : Type} [Fintype ι]

def rows (key : ι → Key) (p : Code X Wire) : Code X (ι × Bool) :=
  .bank ((Finset.univ.image key) ×ˢ Finset.univ)
    (fun k => Expr.sum (Finset.univ.filter (fun i => key i = k.1))
      (fun i => .var (i, k.2))) p

theorem rows_run (key : ι → Key) (p : Code X Wire) (w v : ι → ℝ) (b : ℝ) (acc : X × ℝ) :
    (rows key p).run (fun i => if i.2 then w i.1 else v i.1) b acc =
      p.run (pack (groupedWeight Finset.univ key w) (groupedWeight Finset.univ key v)) b acc := by
  rw [rows, Code.run]
  congr 1
  funext ⟨k, s⟩
  simp only [Finset.mem_product, Finset.mem_univ, and_true, Expr.eval_sum, Expr.eval,
    pack, groupedWeight]
  split
  · cases s <;> rfl
  · rename_i h
    have he : Finset.univ.filter (fun i => key i = k) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      exact fun i hi e => h (Finset.mem_image.mpr ⟨i, hi, e⟩)
    simp [he]

theorem rows_cost (key : ι → Key) (p : Code X Wire) :
    (rows key p).cost ≤ 4 * Fintype.card ι + p.cost := by
  have hf : (∑ k ∈ Finset.univ.image key, (Finset.univ.filter (fun i => key i = k)).card) =
      Fintype.card ι := by
    rw [← Finset.card_univ]
    simp only [Finset.card_eq_sum_ones, Finset.sum_fiberwise_of_maps_to
      (s := Finset.univ) (t := Finset.univ.image key) (g := key)
      (fun _ hi => Finset.mem_image_of_mem key hi)]
  have hk : (Finset.univ.image key).card ≤ Fintype.card ι :=
    Finset.card_image_le.trans Finset.card_univ.le
  simp [rows, Code.cost, Expr.cost, Finset.sum_product_right, hf]
  omega

end
end Lumii.WeightScript
