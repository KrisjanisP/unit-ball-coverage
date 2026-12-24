import Lumii.Localize.QuotaCap

open scoped Classical InnerProductSpace
open Lumii.Reduction Lumii.SphereChart Lumii.SphereDepth Lumii.CapTransfer

namespace Lumii.Localize.Profile
noncomputable section

variable {ι : Type} [Fintype ι]

theorem seen_weaken {X : Type} {P : Search ι X} {w : ι → ℝ} {u : X × ℝ}
    (h : Seen true w P u) : Seen false w P u := by
  induction P with
  | probe x hit => simpa only [Seen] using h
  | planar C =>
    rw [Seen] at h ⊢
    obtain ⟨x, _, hu⟩ := h
    exact ⟨x, by simp, hu⟩
  | loop first order body hf hb =>
    rw [Seen] at h ⊢
    rcases h with h | ⟨i, hi, h⟩
    · exact Or.inl (hf h)
    · exact Or.inr ⟨i, hi, hb i h⟩

def capProfile (L : List ι) (a : ι → Space) (b : ι → ℝ) (c : Space) : Search ι Space :=
  (framedProfile L (fun i => chosenFrame a b (a i)) b (chosenFrame a b c)
    (frame_off a b)).map (chosenFrame a b).symm

theorem cap_complete (L : List ι) (hL : ∀ i, i ∈ L) (a : ι → Space) (b w : ι → ℝ)
    (c : Space) (hw : ∀ i, 0 ≤ w i) :
    Complete (capProfile L a b c) w (fun x => ‖x‖ = 1) (caps a b w)
      (fun x => -⟪c, x⟫_ℝ) := by
  let e := chosenFrame a b
  obtain ⟨valid, cover⟩ :=
    framed_complete L hL (fun i => e (a i)) b w (e c) (frame_off a b) hw
  constructor
  · intro u hu
    rw [capProfile, seen_map] at hu
    obtain ⟨v, hv, rfl⟩ := hu
    obtain ⟨hn, hs⟩ := valid v hv
    have he := capWeight_frame e a b w (e.symm v.1)
    rw [e.apply_symm_apply] at he
    exact ⟨(e.symm.norm_map v.1).trans hn, hs.trans he.le⟩
  · intro x hx
    obtain ⟨v, hv, hs, hc⟩ := cover (e x) ((e.norm_map x).trans hx)
    refine ⟨retag e.symm v, ?_, (capWeight_frame e a b w x).symm.le.trans hs, ?_⟩
    · rw [capProfile, seen_map]
      exact ⟨v, hv, rfl⟩
    · change -⟪c, e.symm v.1⟫_ℝ ≤ -⟪c, x⟫_ℝ
      rw [← e.inner_map_map c (e.symm v.1), e.apply_symm_apply, ← e.inner_map_map c x]
      exact hc

def peakProbe {d : ℕ} (a : ι → Vec (d+1)) (b : ι → ℝ) (c : Vec (d+1)) :
    Search ι (Vec (d+1)) :=
  .probe (peak c axis) (fun i => b i ≤ ⟪a i, peak c axis⟫_ℝ)

def sphereProfile (L : List ι) : (d : ℕ) → (ι → Vec (d+3)) → (ι → ℝ) → Vec (d+3) →
    Search ι (Vec (d+3))
  | 0, a, b, c => capProfile L a b c
  | d+1, a, b, c =>
    .loop (peakProbe a b c) L fun i =>
      if eligible (a i) (b i) then
        (sphereProfile L d (restrictA a b i) (restrictB a b i) (down (a i) (b i) c)).map
          (rim (a i) (b i))
      else peakProbe a b c

theorem sphere_complete (L : List ι) (hL : ∀ i, i ∈ L) (d : ℕ) (a : ι → Vec (d+3))
    (b w : ι → ℝ) (c : Vec (d+3)) (hw : ∀ i, 0 ≤ w i) :
    Complete (sphereProfile L d a b c) w (fun x => ‖x‖ = 1) (caps a b w)
      (fun x => -⟪c, x⟫_ℝ) := by
  induction d generalizing b with
  | zero => exact cap_complete L hL a b w c hw
  | succ d ih =>
    have child (i : ι) := ih (restrictA a b i) (restrictB a b i) (down (a i) (b i) c)
    have probe (need : Bool) (u) : Seen need w (peakProbe a b c) u ↔
        u = (peak c axis, caps a b w (peak c axis)) := by
      simp [peakProbe, Seen, sumAt, select, caps]
    obtain ⟨hp, hmax⟩ := peak_spec c axis axis_unit
    rw [sphereProfile]
    constructor
    · intro u hu
      rw [Seen] at hu
      rcases hu with hu | ⟨i, _, hu⟩
      · rw [(probe _ _).mp hu]
        exact ⟨hp, le_rfl⟩
      by_cases hi : eligible (a i) (b i)
      · rw [ite_eq_left hi, seen_map] at hu
        obtain ⟨v, hv, rfl⟩ := hu
        obtain ⟨hn, hs⟩ := (child i).1 v hv
        refine ⟨rim_unit hi.1 hi.2 hn, ?_⟩
        simp only [retag, caps_atRim]
        exact hs
      · rw [ite_eq_right hi] at hu
        rw [(probe _ _).mp hu]
        exact ⟨hp, le_rfl⟩
    · intro x hx
      have hd : 2 ≤ Module.finrank ℝ (Vec (d+1+3)) := by simp [Vec]
      rcases cap_boundary hd a b c axis x axis_unit hx with
        hk | ⟨i, y, ha, hlo, hhi, hy, he, hc, hk⟩
      · refine ⟨(peak c axis, caps a b w (peak c axis)), ?_, caps_mono hw hk,
          neg_le_neg (hmax x hx)⟩
        rw [Seen]
        exact Or.inl ((probe _ _).mpr rfl)
      have hi : eligible (a i) (b i) := ⟨ha, abs_le.mpr ⟨hlo.le, hhi⟩⟩
      obtain ⟨z, hz, rfl⟩ := rim_onto (by omega) hi.1 hi.2 hy he
      obtain ⟨v, hv, hs, hvCost⟩ := (child i).2 z hz
      refine ⟨retag (rim (a i) (b i)) v, ?_, (caps_mono hw hk).trans ?_,
        neg_le_neg (hc.trans ?_)⟩
      · rw [Seen]
        refine Or.inr ⟨i, hL i, ?_⟩
        rw [ite_eq_left hi, seen_map]
        exact ⟨v, hv, rfl⟩
      · rw [caps_atRim]
        exact hs
      · simp only [retag, rim_inner]
        exact add_le_add_right (neg_le_neg_iff.mp hvCost) _

end
end Lumii.Localize.Profile
