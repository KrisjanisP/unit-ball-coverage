import Lumii.Localize.OfferPlan
import Lumii.Localize.OfferModel
import Lumii.Localize.QuotaFeed

/-! Relate the compiled offers to the search witnesses, then transfer completeness to quotas. -/

namespace Lumii.Localize.Profile

open Lumii.Reduction Lumii.SphereChart Lumii.PlaneCut Lumii.WeightScript Lumii.ScoreBound
open private Lumii.Reduction.Chart.key Lumii.Reduction.Chart.key_pos Lumii.Reduction.Chart.mask
  Lumii.Reduction.sumExpr_eval from Lumii.Reduction.Compiler

variable {ι X : Type} [Fintype ι]

private theorem rows_offers (key : ι → Key) (p : Code X Wire) (w v : ι → ℝ) (b : ℝ) :
    offers (rows key p) (fun i => if i.2 then w i.1 else v i.1) b =
      offers p (pack (groupedWeight Finset.univ key w) (groupedWeight Finset.univ key v)) b := by
  rw [rows, offers]
  congr 1
  funext ⟨k, s⟩
  simp only [Finset.mem_product, Finset.mem_univ, and_true, Expr.eval_sum, Expr.eval,
    pack, groupedWeight]
  split
  · cases s <;> rfl
  · rename_i h
    have he : Finset.univ.filter (fun i => key i = k) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      exact fun i hi e => h (Finset.mem_image.mpr ⟨i, hi, e⟩)
    simp [he]

private theorem chart_accounts (C : Chart ι X) (w : ι → ℝ) :
    Accounts C.put Set.univ (Finset.univ.image (Lumii.Reduction.Chart.key C)) (C.score w)
      (offers C.compile w 0) := by
  classical
  have hwire : (fun j : ι × Bool =>
      if j ∈ Lumii.Reduction.Chart.mask C then (Expr.var j.1).eval w else 0) =
      fun j => if j.2 then select C.inside w j.1 else select C.outside w j.1 := by
    funext ⟨i, s⟩
    cases s <;> simp [Lumii.Reduction.Chart.mask, select, Expr.eval]
  simp only [Chart.compile, offers, Lumii.Reduction.sumExpr_eval, zero_add, hwire, rows_offers]
  have h := plan_accounts C.put _ (Lumii.Reduction.Chart.key_pos C)
    (groupedWeight Finset.univ (Lumii.Reduction.Chart.key C) (select C.inside w))
    (groupedWeight Finset.univ (Lumii.Reduction.Chart.key C) (select C.outside w))
    (sumAt C.full w)
  simp only [grouped_realScore_eq] at h
  exact h

theorem compile_seen (P : Search ι X) (w : ι → ℝ) (u : X × ℝ) :
    (u ∈ offers P.compile w 0 → Seen false w P u) ∧
      (Seen true w P u → u ∈ offers P.compile w 0) := by
  induction P with
  | probe x hit =>
    simp only [Search.compile, offers, Lumii.Reduction.sumExpr_eval, zero_add,
      List.mem_singleton, Seen]
    exact ⟨id, id⟩
  | planar C =>
    simp only [Search.compile, Seen]
    obtain ⟨sound, cover⟩ := chart_accounts C w
    constructor
    · intro hu
      obtain ⟨x, _, he⟩ := sound u hu
      exact ⟨x, by simp, he⟩
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨i, j, hne, hi, hj⟩ := hx trivial
      exact cover x (Set.mem_univ _) ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ i),
        _, Finset.mem_image_of_mem _ (Finset.mem_univ j), hne, hi, hj⟩
  | loop first order body hf hb =>
    simp only [Search.compile, offers, List.mem_append, mem_batch, Seen]
    constructor
    · rintro (hu | ⟨i, hi, hu⟩)
      · exact Or.inl (hf.1 hu)
      · exact Or.inr ⟨i, hi, (hb i).1 hu⟩
    · rintro (hu | ⟨i, hi, hu⟩)
      · exact Or.inl (hf.2 hu)
      · exact Or.inr ⟨i, hi, (hb i).2 hu⟩

theorem Complete.dominates {P : Search ι X} {w : ι → ℕ} {level : X → ℕ} {cost : X → ℝ}
    (h : Complete P (fun i => (w i : ℝ)) (fun _ => True) (fun x => (level x : ℝ)) cost) :
    Dominates level cost (natOffers P.compile w) := by
  have hs := compile_seen P (fun i => (w i : ℝ))
  have hc := natOffers_cast P.compile w fun u hu =>
    seen_nonneg (fun i => Nat.cast_nonneg (w i)) ((hs u).1 hu)
  constructor
  · intro u hu
    have hm : (u.1, (u.2 : ℝ)) ∈ offers P.compile (fun i => (w i : ℝ)) 0 := by
      rw [← hc]
      exact List.mem_map_of_mem hu
    have hl : (u.2 : ℝ) ≤ (level u.1 : ℝ) := (h.1 _ ((hs _).1 hm)).2
    exact_mod_cast hl
  · intro x
    obtain ⟨u, hu, hl, hcost⟩ := h.2 x trivial
    have hm := (hs u).2 hu
    rw [← hc] at hm
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hm
    refine ⟨v, hv, ?_, hcost⟩
    change (level x : ℝ) ≤ (v.2 : ℝ) at hl
    exact_mod_cast hl

end Lumii.Localize.Profile
