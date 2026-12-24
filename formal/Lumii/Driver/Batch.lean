import Lumii.Driver.Pack

/-! A fixed number of records can share one header. The word order
agrees with that of a tape of the individual records. -/

namespace Lumii.Driver
noncomputable section

instance {m : ℕ} {B : Type} [Pack B] : Pack (Fin m → B) where
  width := m * width B
  fields f j :=
    let ij := finProdFinEquiv.symm j
    fields (f ij.1) ij.2

theorem Circuit.batch {X A B : Type} [Pack A] [Pack B]
    {m : ℕ} {a : X → A} {f : X → Fin m → B} :
    Circuit a f ↔ ∀ i, Circuit a (fun x => f x i) := by
  constructor
  · intro h i j
    obtain ⟨e, he⟩ := h (finProdFinEquiv (i, j))
    exact ⟨e, fun x => by simpa only [fields, Equiv.symm_apply_apply] using he x⟩
  · intro h k
    let ij := finProdFinEquiv.symm (show Fin (m * width B) from k)
    exact h ij.1 ij.2

theorem words_batch {B : Type} [Pack B] {m : ℕ} (f : Fin m → B) :
    words f = rows ((List.finRange m).map f) := by
  rw [words, List.ofFn_mul, rows, List.flatMap_map, List.flatMap, ← List.ofFn_eq_map]
  have hidx (i : Fin m) (j : Fin (width B)) (h : i.val * width B + j.val < m * width B) :
      (⟨i.val * width B + j.val, h⟩ : Fin (m * width B)) = finProdFinEquiv (i, j) :=
    Fin.ext (show i.val * width B + j.val = j.val + width B * i.val by ac_rfl)
  simp only [fields, hidx, Equiv.symm_apply_apply, words]

theorem rows_batch {B : Type} [Pack B] {n m : ℕ} (f : Fin n → Fin m → B) :
    rows ((List.finRange n).map f) =
      rows (((List.finRange n) ×ˢ (List.finRange m)).map (fun p => f p.1 p.2)) := by
  generalize List.finRange n = L
  induction L with
  | nil => simp [rows]
  | cons i L ih =>
    simp only [List.map_cons, rows, List.flatMap_cons, words_batch, List.product_cons,
      List.map_append, List.map_map, List.flatMap_append, Function.comp_def] at ih ⊢
    exact congrArg (List.append (rows ((List.finRange m).map (f i)))) ih

end
end Lumii.Driver
