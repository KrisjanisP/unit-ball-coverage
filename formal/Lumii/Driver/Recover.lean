import Lumii.Driver.Encoding

/-! Read a maximizing set of input indices from the numeric labels of an optimal ball. -/

namespace Lumii.Driver
noncomputable section
open scoped Classical

variable {D n : ℕ}

def paired (n : ℕ) (L : List ℝ) : Finset (Fin n) :=
  Finset.univ.filter fun i => (2 * (i.val:ℝ)) ∈ L ∧ (2 * (i.val:ℝ) + 1) ∈ L

private theorem pairIndex_mk (i : Fin n) (j : Fin 2) (h : 2 * i.val + j.val < n * 2) :
    pairIndex n ⟨2 * i.val + j.val, h⟩ = (i, finTwoEquiv j) := by
  have hij : (⟨2 * i.val + j.val, h⟩ : Fin (n * 2)) = finProdFinEquiv (i, j) :=
    Fin.ext (show 2 * i.val + j.val = j.val + 2 * i.val from Nat.add_comm _ _)
  rw [hij, pairIndex, Equiv.trans_apply, Equiv.symm_apply_apply]
  rfl

private theorem pairIndex_symm_false (i : Fin n) :
    ((pairIndex n).symm (i, false)).val = 2 * i.val := by
  have hi : 2 * i.val < n * 2 := by have := i.isLt; omega
  have h : pairIndex n ⟨2 * i.val, hi⟩ = (i, false) :=
    pairIndex_mk i ⟨0, by omega⟩ hi
  exact congrArg Fin.val ((pairIndex n).symm_apply_eq.mpr h.symm)

private theorem pairIndex_symm_true (i : Fin n) :
    ((pairIndex n).symm (i, true)).val = 2 * i.val + 1 := by
  have hi : 2 * i.val + 1 < n * 2 := by have := i.isLt; omega
  have h : pairIndex n ⟨2 * i.val + 1, hi⟩ = (i, true) :=
    pairIndex_mk i ⟨1, by omega⟩ hi
  exact congrArg Fin.val ((pairIndex n).symm_apply_eq.mpr h.symm)

private theorem mem_covered_map {m : ℕ} (q : Fin m → Reduction.Vec D) (x : Reduction.Vec D)
    (k : Fin m) :
    (k.val : ℝ) ∈ (covered q x).map (fun j => (j.val : ℝ)) ↔ dist x (q k) ≤ 1 := by
  rw [List.mem_map]
  constructor
  · rintro ⟨j, hj, hjk⟩
    have heq : j = k := Fin.ext (Nat.cast_injective hjk)
    exact (mem_covered q x k).mp (heq ▸ hj)
  · intro hk
    exact ⟨k, (mem_covered q x k).mpr hk, rfl⟩

theorem paired_optimal (hd : 2 ≤ D) (p : Fin n → Fin D → ℤ) (hin : Function.Injective p)
    (x : Reduction.Vec D)
    (hx : ∀ y, (covered (encoded hd p) y).length ≤ (covered (encoded hd p) x).length) :
    let L := (covered (encoded hd p) x).map (fun i => (i.val:ℝ))
    (paired n L).card = Lens.incidence p ∧ Lens.coplanar p (paired n L) := by
  intro L
  obtain ⟨_, _, ⟨y₀, hy₀⟩, hub, hrec⟩ := Lens.rational_encoding hd p hin
  have hx_opt : Lens.hits (Lens.targets hd (Lens.height p) p) x =
      Fintype.card (Fin n) + Lens.incidence p := by
    apply le_antisymm (hub x)
    rw [← hy₀, ← encoded_count hd p y₀, ← encoded_count hd p x]
    exact hx y₀
  obtain ⟨hcard, hcop, _⟩ := hrec x hx_opt
  have hEq : paired n L = Lens.doubles (Lens.targets hd (Lens.height p) p) x := by
    ext i
    have h0 : (((pairIndex n).symm (i, false)).val : ℝ) = 2 * (i.val : ℝ) := by
      simp only [pairIndex_symm_false, Nat.cast_mul, Nat.cast_ofNat]
    have h1 : (((pairIndex n).symm (i, true)).val : ℝ) = 2 * (i.val : ℝ) + 1 := by
      simp only [pairIndex_symm_true, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    simp only [paired, Lens.doubles, Finset.mem_filter, Finset.mem_univ, true_and,
      Bool.forall_bool]
    rw [← h1, ← h0]
    dsimp only [L]
    rw [mem_covered_map, mem_covered_map]
    simp only [encoded, Equiv.apply_symm_apply]
  rw [hEq]
  exact ⟨hcard, hcop⟩

end
end Lumii.Driver
