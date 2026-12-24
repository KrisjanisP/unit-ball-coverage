import Lumii.PlaneCut.Trace.Patterns

/-! The largest accepted threshold is a pivot for the whole list, ties included. -/

namespace Lumii.PlaneCut.Trace
noncomputable section
open scoped Classical
variable {K Q : Type} [Channels K] {m : Mode}

def Patterns.cut (T : Scalar K Q) (x : Q → ℝ)
    (D : Patterns (fun (p : K × K) (q : Q) => T p.2 q < T p.1 q) m) :
    Patterns (fun k q => T k q < x q) m where
  list L := (fun _ => False) ::
    (L ×ˢ D.list (L ×ˢ L)).map (fun p k => ¬ p.2 (k, p.1))
  recipe := D.recipe.pivot
  realizes L := by rw [Recipe.list_pivot,D.realizes]
  A := 1 + D.A
  h := 2 * D.h + 1
  size L := by
    simp only [List.length_cons, List.length_map, List.length_product]
    have hd := D.size (L ×ˢ L)
    simp only [List.length_product] at hd
    have hb : 1 + L.length * L.length ≤ (1 + L.length)^2 := by nlinarith
    have hp : (1 + L.length * L.length)^D.h ≤ ((1 + L.length)^2)^D.h :=
      Nat.pow_le_pow_left hb _
    have hmul := Nat.mul_le_mul_left L.length (le_trans hd (Nat.mul_le_mul_left D.A hp))
    have hpos : 1 ≤ (1 + L.length)^(2 * D.h) := Nat.one_le_pow _ _ (by omega)
    rw [← pow_mul] at hmul
    rw [pow_add, pow_one]
    nlinarith
  covers L q := by
    by_cases hex : ∃ k ∈ L, T k q < x q
    · let S := L.toFinset.filter (fun k => T k q < x q)
      have hs : S.Nonempty := by
        obtain ⟨k, hk, hlt⟩ := hex
        exact ⟨k, by simp [S, hk, hlt]⟩
      obtain ⟨y, hy, hmax⟩ := Finset.exists_max_image S (fun k => T k q) hs
      have hyL : y ∈ L := by simpa [S] using (Finset.mem_filter.mp hy).1
      have hyx : T y q < x q := (Finset.mem_filter.mp hy).2
      obtain ⟨U, hU, hcover⟩ := D.covers (L ×ˢ L) q
      refine ⟨fun k => ¬ U (k,y), ?_, ?_⟩
      · apply List.mem_cons_of_mem
        exact List.mem_map_of_mem (List.mem_product.mpr ⟨hyL, hU⟩ : (y,U) ∈ _)
      · intro k hk
        have he := hcover (k,y) (List.mem_product.mpr ⟨hk,hyL⟩)
        simp only at he
        change (¬ U (k,y)) ↔ T k q < x q
        rw [he, not_lt]
        constructor
        · intro hky
          exact lt_of_le_of_lt hky hyx
        · intro hkx
          exact hmax k (by simp [S, hk, hkx])
    · refine ⟨fun _ => False, by simp, ?_⟩
      intro k hk
      simp only [false_iff]
      exact fun h => hex ⟨k,hk,h⟩

end
end Lumii.PlaneCut.Trace
