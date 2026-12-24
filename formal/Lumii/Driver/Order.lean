import Lumii.Driver.Emit

/-! The filter preserves exactly the labels of the successful tests. -/

namespace Lumii.Driver
noncomputable section

theorem emit_indices {n : ℕ} (f : Fin n → Bool) :
    emit ((List.finRange n).map f).reverse =
      ((List.finRange n).filter f).map (fun i => (i.val:ℝ)) := by
  induction n with
  | zero =>
    simp [emit]
  | succ n ih =>
    rw [List.finRange_succ_last]
    simp only [List.map_append, List.map_map, List.map_cons, List.map_nil,
      List.reverse_append, List.reverse_singleton, List.singleton_append,
      emit, List.length_reverse, List.length_map, List.length_finRange,
      List.filter_append, List.filter_map]
    rw [ih (f ∘ Fin.castSucc)]
    cases h : f (Fin.last n) <;> simp [h]

theorem fin_perm (n : ℕ) :
    (List.finRange n).Perm (Finset.univ : Finset (Fin n)).toList := by
  rw [List.perm_ext_iff_of_nodup (List.nodup_finRange n) (Finset.nodup_toList _)]
  intro i
  simp [List.mem_finRange, Finset.mem_toList]

end
end Lumii.Driver
