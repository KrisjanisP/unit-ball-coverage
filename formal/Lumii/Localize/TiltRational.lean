import Lumii.Localize.TiltSites

namespace Lumii.Localize.Tilt

open Lumii.ScoreBound
noncomputable section

variable {d m e r N : ℕ}

private theorem spot_ne {a x : ℝ} {i : ℕ} (ha : 4 * (N : ℝ) + 2 < a) (hi : i < N)
    (s : Bool) (hx : 0 ≤ x ∧ x < 1) : spot a i s ≠ x := by
  have hi' : (i : ℝ) < N := by exact_mod_cast hi
  unfold spot
  split <;> linarith [Nat.cast_nonneg (α := ℝ) i]

private theorem spot_inj {a : ℝ} {i k : ℕ} {s t : Bool} (ha : 4 * (N : ℝ) + 2 < a)
    (hi : i < N) (hk : k < N) (h : spot a i s = spot a k t) : i = k ∧ s = t := by
  have hi' : (i : ℝ) < N := by exact_mod_cast hi
  have hk' : (k : ℝ) < N := by exact_mod_cast hk
  have hst : s = t := by
    by_contra hne
    cases s <;> cases t <;> simp [spot] at hne h <;>
      linarith [Nat.cast_nonneg (α := ℝ) i, Nat.cast_nonneg (α := ℝ) k]
  subst t
  unfold spot at h
  have hik : (i : ℝ) = k := by linarith
  exact ⟨by exact_mod_cast hik, rfl⟩

private theorem injective_sum {α β γ : Type} {f : α ⊕ β → γ}
    (hl : Function.Injective (fun i => f (.inl i)))
    (hr : Function.Injective (fun i => f (.inr i)))
    (hne : ∀ i j, f (.inl i) ≠ f (.inr j)) : Function.Injective f := by
  rintro (i | i) (j | j) h
  · exact congrArg Sum.inl (hl h)
  · exact (hne i j h).elim
  · exact (hne j i h.symm).elim
  · exact congrArg Sum.inr (hr h)

private theorem vertical_injective (hN : 0 < N) (he : 2 * e + 1 ≤ N) :
    Function.Injective (fun i : Label 1 (e + 1) ⊕ Fin e ⊕ Fin r =>
      loc (d := d) (m := m) N (.inr i) 0) := by
  have hr : 4 * (N : ℝ) + 2 < R d N := by linarith [scale_H d hN, scale_R d hN]
  have core (i : Fin (e + 1)) : i.val < N := by omega
  have extra (i : Fin e) : e + 1 + i.val < N := by omega
  refine injective_sum ?_ (injective_sum ?_ ?_ ?_) ?_
  · rintro ⟨u,i,s⟩ ⟨v,k,t⟩ h
    simp only [loc, point_zero] at h
    obtain ⟨hik, hst⟩ := spot_inj hr (core i) (core k) h
    exact Prod.ext (Subsingleton.elim u v) (Prod.ext (Fin.ext hik) hst)
  · intro i k h
    simp only [loc, point_zero] at h
    exact Fin.ext (Nat.add_left_cancel (spot_inj hr (extra i) (extra k) h).1)
  · intro i k h
    simp only [loc, point_zero, padVal] at h
    apply Fin.ext
    have hik := (div_left_inj' (show (r + 1 : ℝ) ≠ 0 by positivity)).mp h
    exact_mod_cast hik
  · intro i k h
    simp only [loc, point_zero] at h
    exact spot_ne hr (extra i) false (padVal_range k) h
  · rintro ⟨u,i,s⟩ (k | k) h <;> simp only [loc, point_zero] at h
    · have hik := (spot_inj hr (core i) (extra k) h).1
      omega
    · exact spot_ne hr (core i) s (padVal_range k) h

theorem sites_injective (hN : 0 < N) (hm : m ≤ N) (he : 2 * e + 1 ≤ N) :
    Function.Injective (sites (d := d) (m := m) (e := e) (r := r) N) := by
  have nz (i : Fin m) (s : Bool) : spot (A d N) i.val s ≠ 0 :=
    spot_ne (scale_A d hN) (i.isLt.trans_le hm) s ⟨le_rfl, zero_lt_one⟩
  suffices hl : Function.Injective (loc (d := d) (m := m) (e := e) (r := r) N) from
    (smul_right_injective (Point (d + 1)) (inv_ne_zero (radius_pos d hN).ne')).comp hl
  refine injective_sum ?_ ?_ ?_
  · rintro ⟨u,i,s⟩ ⟨v,k,t⟩ h
    have hu := congrArg (fun x : Point (d + 1) => x u.succ) h
    simp [loc] at hu
    split at hu
    · rename_i huv
      obtain ⟨hik, hst⟩ := spot_inj (scale_A d hN) (i.isLt.trans_le hm) (k.isLt.trans_le hm) hu
      exact Prod.ext huv (Prod.ext (Fin.ext hik) hst)
    · exact (nz i s hu).elim
  · intro i k h
    exact vertical_injective (d := d) (m := m) hN he
      (congrArg (fun x : Point (d + 1) => x 0) h)
  · rintro ⟨u,i,s⟩ (k | k | k) h
    all_goals
      have hu := congrArg (fun x : Point (d + 1) => x u.succ) h
      exact nz i s (by simpa [loc] using hu)

private theorem spot_rational (a : ℚ) (i : ℕ) (s : Bool) :
    ∃ t : ℚ, spot (a : ℝ) i s = (t : ℝ) := by
  refine ⟨4 * (i : ℚ) + if s then a - 1 else -(a - 1), ?_⟩
  cases s <;> simp [spot]

theorem sites_rational (N : ℕ) (i : Tag d m e r) (j : Fin (d + 1)) :
    ∃ t : ℚ, sites N i j = (t : ℝ) := by
  let t : ℚ := 64 * (d + 1 : ℚ) * (N : ℚ)^2
  let rad : ℚ := t^2 + (2 * (N : ℚ))^2
  have hr : R d N = (rad : ℝ) := by simp [R, T, rad, t]
  suffices hl : ∃ q : ℚ, loc N i j = (q : ℝ) by
    obtain ⟨q,hq⟩ := hl
    refine ⟨rad⁻¹ * q, ?_⟩
    rw [sites, PiLp.smul_apply, smul_eq_mul, hr, hq, Rat.cast_mul, Rat.cast_inv]
  rcases i with ⟨u,k,s⟩ | ⟨_,k,s⟩ | k | k <;> cases j using Fin.cases <;>
    simp only [loc, point_zero, point_succ]
  · exact ⟨2 * t * (2 * (N : ℚ)), by simp [H, T, t]⟩
  · split
    · have ha : A d N = ((t^2 - (2 * (N : ℚ))^2 : ℚ) : ℝ) := by simp [A, T, t]
      rw [ha]
      exact spot_rational _ _ _
    · exact ⟨0, by simp⟩
  · rw [hr]
    exact spot_rational _ _ _
  · exact ⟨0, by simp⟩
  · rw [hr]
    exact spot_rational _ _ _
  · exact ⟨0, by simp⟩
  · exact ⟨(k.val : ℚ) / (r + 1 : ℚ), by simp [padVal]⟩
  · exact ⟨0, by simp⟩

end
end Lumii.Localize.Tilt
