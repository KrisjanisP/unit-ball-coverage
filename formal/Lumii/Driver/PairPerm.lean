import Lumii.Driver.TangentCircuit
import Lumii.Driver.Order

/-! Enumerate the paired labels before mapping to possibly coincident rows. -/

open Lumii.SphereChart Lumii.PlaneCut

namespace Lumii.Driver

theorem pair_perm {n : ℕ} (a : Fin n → Space) (b w : Fin n → ℝ) (r : ℝ) :
    ((List.finRange n).flatMap (fun i =>
      [tangentRow a b w r (i, false), tangentRow a b w r (i, true)])).Perm
      (MachineCircles.tape (Tangent.center a b r) (Tangent.square a b r)
        (Tangent.inside a b w) (Tangent.exterior a b w)) := by
  have hbool : ([false, true] : List Bool).Nodup := by simp
  have hlabels : (List.finRange n ×ˢ [false, true]).Perm
      (Finset.univ : Finset (Fin n × Bool)).toList := by
    rw [List.perm_ext_iff_of_nodup ((List.nodup_finRange n).product hbool)
      (Finset.nodup_toList _)]
    rintro ⟨i, k⟩
    cases k <;> simp
  change List.Perm _ ((Finset.univ : Finset (Fin n × Bool)).toList.map (tangentRow a b w r))
  simpa only [SProd.sprod, List.instSProd, List.product, List.map_flatMap,
    List.map_cons, List.map_nil] using hlabels.map (tangentRow a b w r)

end Lumii.Driver
