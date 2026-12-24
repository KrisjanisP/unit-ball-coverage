import Lumii.PlaneCut.Reduce.Scale

/-!
The same query is restricted at every merge, though it may be represented
by different masks. A repeated key has one bit and contributes one hit
per occurrence. Extra masks need not be realizable geometric queries.
-/

namespace Lumii.PlaneCut.Reduce
noncomputable section
open scoped Classical

structure Catalogue (K : Type*) where
  query : Set K → Prop
  masks : List K → Finset (Set K)
  A : ℕ
  h : ℕ
  size : ∀ L, (masks L).card ≤ A * (1 + L.length)^h
  covers : ∀ L E, query E → ∃ U ∈ masks L, ∀ k ∈ L, k ∈ E ↔ k ∈ U

variable {K : Type*}

def Catalogue.limit (C : Catalogue K) := cutoff C.A C.h

theorem Catalogue.limit_pos (C : Catalogue K) : 0 < C.limit := cutoff_pos _ _

structure Halver (C : Catalogue K) where
  half : List K → List K
  spec : ∀ (L : List K) (m : ℕ), L.length = 2*m → C.limit ≤ L.length →
    (half L).Sublist L ∧ (half L).length = m ∧
      ∀ E, C.query E → |freq (half L) E - freq L E| ≤ err L.length

theorem freq_congr (L : List K) {U V : Set K} (h : ∀ x ∈ L, x ∈ U ↔ x ∈ V) :
    freq L U = freq L V := by
  have he : L.map (mark U) = L.map (mark V) := List.map_congr_left fun x hx => by
    simp only [mark, h x hx]
  rw [freq, freq, hits, hits, he]

theorem freq_append (L R : List K) (h : L.length = R.length) (U : Set K) :
    freq (L ++ R) U = (freq L U + freq R U) / 2 := by
  simp only [freq, hits, List.map_append, List.sum_append, List.length_append, h,
    Nat.cast_add, ← add_div, div_div, mul_two]

end
end Lumii.PlaneCut.Reduce
