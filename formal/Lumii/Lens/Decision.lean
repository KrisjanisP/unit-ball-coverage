import Lumii.Lens.Encoding

/-! Coordinate bounds, the degeneracy threshold and recovery from covered labels. -/

namespace Lumii.Lens

open Finset

/-- Coordinate bound for the rational construction, including empty inputs. -/
def height {D : ℕ} {ι : Type} [Fintype ι] (p : ι → Fin D → ℤ) :=
  max 2 (Finset.univ.sup fun i => Finset.univ.sup fun j => (p i j).natAbs)

theorem height_spec {D : ℕ} {ι : Type} [Fintype ι] (p : ι → Fin D → ℤ) :
    2 ≤ height p ∧ ∀ i j, |p i j| ≤ (height p : ℤ) := by
  refine ⟨le_max_left _ _, fun i j => ?_⟩
  rw [← Int.natCast_natAbs]
  apply Int.ofNat_le.mpr
  unfold height
  exact le_max_of_le_right (le_sup_of_le (mem_univ i) (le_sup_of_le (mem_univ j) le_rfl))

/-- Each integer point supplies two distinct rational sites. The maximum score
is the input size plus the maximum hyperplane incidence. -/
theorem rational_encoding {D : ℕ} (hd : 2 ≤ D) {ι : Type} [Fintype ι] [DecidableEq ι]
    (p : ι → Fin D → ℤ) (hin : Function.Injective p) :
    let q := targets hd (height p) p
    let H := incidence p
    Fintype.card (ι × Bool) = 2 * Fintype.card ι ∧
      Function.Injective q ∧ (∃ y, hits q y = Fintype.card ι + H) ∧
      (∀ y, hits q y ≤ Fintype.card ι + H) ∧
      ∀ y, hits q y = Fintype.card ι + H →
        (doubles q y).card = H ∧ coplanar p (doubles q y) ∧
          ∀ i, ∃ s, dist y (q (i, s)) ≤ 1 := by
  obtain ⟨hU, hp⟩ := height_spec p
  exact ⟨by rw [Fintype.card_prod, Fintype.card_bool, Nat.mul_comm], encoding hd hU p hp hin⟩

/-- A centre meets the threshold exactly when some `D+1` inputs share a hyperplane. -/
theorem degeneracy_iff {D : ℕ} (hd : 2 ≤ D) {ι : Type} [Fintype ι] [DecidableEq ι]
    (p : ι → Fin D → ℤ) (hin : Function.Injective p) :
    (∃ J, coplanar p J ∧ J.card = D+1) ↔
      ∃ y, Fintype.card ι + (D+1) ≤ hits (targets hd (height p) p) y := by
  obtain ⟨_, _, ⟨x, hx⟩, hub, _⟩ := rational_encoding hd p hin
  obtain ⟨⟨I, hI, hcard⟩, hmax⟩ := incidence_spec hd p
  constructor
  · rintro ⟨J, hJ, hsize⟩
    refine ⟨x, ?_⟩
    rw [hx, ← hsize]
    exact Nat.add_le_add_left (hmax J hJ) _
  · rintro ⟨y, hy⟩
    have hle : D+1 ≤ I.card := hcard.symm ▸ Nat.le_of_add_le_add_left (hy.trans (hub y))
    obtain ⟨J, hsub, hsize⟩ := exists_subset_card_eq hle
    obtain ⟨b, γ, hb, hi⟩ := hI
    exact ⟨J, ⟨b, γ, hb, fun i h => hi i (hsub h)⟩, hsize⟩

/-- The labels covered by any optimal centre suffice to recover a largest
coplanar subset, and every input has at least one covered label. -/
theorem labels_recover {D : ℕ} (hd : 2 ≤ D) {ι : Type} [Fintype ι] [DecidableEq ι]
    (p : ι → Fin D → ℤ) (hin : Function.Injective p)
    (S : Finset (ι × Bool)) (y : EuclideanSpace ℝ (Fin D))
    (hS : ∀ t, t ∈ S ↔ dist y (targets hd (height p) p t) ≤ 1)
    (hy : ∀ x, hits (targets hd (height p) p) x ≤ hits (targets hd (height p) p) y) :
    let I := Finset.univ.filter (fun i => (i, true) ∈ S ∧ (i, false) ∈ S)
    I.card = incidence p ∧ coplanar p I ∧ (∀ i, (i, true) ∈ S ∨ (i, false) ∈ S) := by
  intro I
  obtain ⟨_, _, ⟨x, hx⟩, hub, recover⟩ := rational_encoding hd p hin
  obtain ⟨hcard, hplane, hall⟩ := recover y (le_antisymm (hub y) (hx ▸ hy x))
  have hI : I = doubles (targets hd (height p) p) y := by
    ext i
    simp only [I, doubles, mem_filter, mem_univ, true_and, hS, Bool.forall_bool, and_comm]
  rw [hI]
  refine ⟨hcard, hplane, fun i => ?_⟩
  rw [hS, hS, or_comm]
  exact Bool.exists_bool.mp (hall i)

end Lumii.Lens
