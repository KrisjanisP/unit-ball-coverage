import Lumii.PlaneCut.Reduce.Catalogue

/-! The last halvings at the root telescope, with no height factor. -/

namespace Lumii.PlaneCut.Reduce
noncomputable section
open scoped Classical
variable {K : Type*} {C : Catalogue K}

def Halver.trim (D : Halver C) (a : ℕ) : ℕ → List K → List K
  | 0, L => L
  | h+1, L => if h < a then L else D.trim a h (D.half L)

theorem Halver.trim_bound (D : Halver C) (a h : ℕ)
    (ha : C.limit ≤ 2^a) (L : List K) (hl : L.length = 2^h) :
    (D.trim a h L).Sublist L ∧ (D.trim a h L).length = 2^min h a ∧
    ∀ E, C.query E → |freq (D.trim a h L) E - freq L E| ≤
      7 * err (2^min h a) - 7 * err (2^h) := by
  induction h generalizing L with
  | zero =>
    simp [Halver.trim, hl]
  | succ h ih =>
    by_cases hh : h < a
    · simp [Halver.trim, hh, hl]
    · have hah : a ≤ h := by omega
      have hlen : L.length = 2 * 2^h := by rw [hl, pow_succ]; ring
      have hlim : C.limit ≤ L.length := by
        rw [hl]
        exact ha.trans (Nat.pow_le_pow_right (by decide) (by omega))
      obtain ⟨hs, hn, he⟩ := D.spec L (2^h) hlen hlim
      obtain ⟨hts, htn, hte⟩ := ih (D.half L) hn
      have hmin : min (h+1) a = a := Nat.min_eq_right (by omega)
      have hmin' : min h a = a := Nat.min_eq_right hah
      rw [hmin'] at htn hte
      simp only [Halver.trim, hh, ite_false, hmin]
      refine ⟨hts.trans hs, htn, ?_⟩
      intro E hE
      have htri := abs_sub_le (freq (D.trim a h (D.half L)) E) (freq (D.half L) E) (freq L E)
      have hd := err_double (2^h) (by positivity)
      have he' := he E hE
      have ht' := hte E hE
      rw [hlen] at he'
      have hp : 2^(h+1) = 2 * 2^h := by rw [pow_succ]; ring
      rw [hp]
      linarith

theorem Halver.trim_spec (D : Halver C) (a h : ℕ) (ha : C.limit ≤ 2^a)
    (L : List K) (hl : L.length = 2^h) :
    (D.trim a h L).Sublist L ∧ (D.trim a h L).length = 2^min h a ∧
    ∀ E, C.query E → |freq (D.trim a h L) E - freq L E| ≤ 7 * err (2^a) := by
  obtain ⟨hs, hn, he⟩ := D.trim_bound a h ha L hl
  refine ⟨hs, hn, ?_⟩
  intro E hE
  by_cases hah : a ≤ h
  · rw [Nat.min_eq_right hah] at he
    have := err_nonneg (2^h)
    linarith [he E hE]
  · have hh : h < a := by omega
    rw [Nat.min_eq_left (by omega : h ≤ a)] at he
    have he' := he E hE
    have := err_nonneg (2^a)
    linarith

end
end Lumii.PlaneCut.Reduce
