import Lumii.Driver.CircleOracle
import Lumii.Driver.Order

/-! Read any input permutation in physical order, including identical records. -/

namespace Lumii.Driver

open Lumii.SphereChart Lumii.PlaneCut

theorem reindex_rows {I : Type} [Fintype I] (f : I → Input.Row)
    (L : List Input.Row) (h : L.Perm (Finset.univ.toList.map f)) :
    ∃ e : Fin (Fintype.card I) ≃ I, L = (List.finRange _).map (fun i => f (e i)) := by
  have hlift := congrFun (congrFun (List.eq_map_comp_perm f) L)
    (Finset.univ : Finset I).toList
  obtain ⟨K, hmap, hperm⟩ := hlift.mpr h
  have hlen : K.length = Fintype.card I := hperm.length_eq.trans (Finset.length_toList _)
  have hb : Function.Bijective K.get := by
    refine ⟨List.nodup_iff_injective_get.mp (hperm.nodup_iff.mpr (Finset.nodup_toList _)), ?_⟩
    intro i
    exact List.mem_iff_get.mp (hperm.mem_iff.mpr (Finset.mem_toList.mpr (Finset.mem_univ i)))
  refine ⟨(finCongr hlen.symm).trans (Equiv.ofBijective K.get hb), ?_⟩
  calc
    L = K.map f := hmap
    _ = List.ofFn (fun i => f (K.get i)) := by
      rw [List.ofFn_comp', List.ofFn_get]
    _ = List.ofFn (fun i : Fin (Fintype.card I) => f (K.get (Fin.cast hlen.symm i))) :=
      List.ofFn_congr hlen _
    _ = _ := by
      rw [List.finRange, List.map_ofFn]
      rfl

theorem reindex_score {I : Type} [Fintype I] {n : ℕ} (e : Fin n ≃ I)
    (z : I → Plane) (q w v : I → ℝ) (x : Plane) :
    CapTransfer.circleScore (z ∘ e) (q ∘ e) (w ∘ e) (v ∘ e) x =
      CapTransfer.circleScore z q w v x := by
  classical
  unfold CapTransfer.circleScore
  exact e.sum_comp (fun i => (if ‖x - z i‖ ^ 2 ≤ q i then w i else 0) +
    (if q i ≤ ‖x - z i‖ ^ 2 then v i else 0))

end Lumii.Driver
