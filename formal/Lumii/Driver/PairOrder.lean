import Lumii.Driver.Interface

/-! A tape of paired records is the ordinary input tape of twice the length. -/

open Lumii.Reduction

namespace Lumii.Driver
noncomputable section

def pairIndex (n : ℕ) : Fin (n * 2) ≃ Fin n × Bool :=
  finProdFinEquiv.symm.trans (Equiv.prodCongr (Equiv.refl _) finTwoEquiv)

theorem pair_rows {A : Type} [Pack A] {n : ℕ} (q : Fin n × Bool → A) :
    rows ((List.finRange n).map (fun i => (q (i,false),q (i,true)))) =
      rows ((List.finRange (n * 2)).map (fun j => q (pairIndex n j))) := by
  rw [rows, rows, List.flatMap_map, List.flatMap_map, List.flatMap, List.flatMap,
    ← List.ofFn_eq_map, ← List.ofFn_eq_map, List.ofFn_mul]
  have hpair (i : Fin n) (j : Fin 2) (h : i.val * 2 + j.val < n * 2) :
      pairIndex n ⟨i.val * 2 + j.val,h⟩ = (i,finTwoEquiv j) := by
    have hij : (⟨i.val * 2 + j.val,h⟩ : Fin (n * 2)) = finProdFinEquiv (i,j) :=
      Fin.ext (show i.val * 2 + j.val = j.val + 2 * i.val by ac_rfl)
    rw [hij, pairIndex, Equiv.trans_apply, Equiv.symm_apply_apply]
    rfl
  simp only [hpair]
  rw [List.flatten_flatten, ← List.ofFn_comp']
  congr 1
  rw [List.ofFn_inj]
  funext i
  rw [words_prod, List.ofFn_succ, List.ofFn_succ, List.ofFn_zero,
    List.flatten_cons, List.flatten_cons, List.flatten_nil, List.append_nil]
  rfl

end
end Lumii.Driver
