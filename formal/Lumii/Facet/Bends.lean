import Lumii.Facet.Edges

/-! Signed chords select the concave supports of the thirteen-edge walk in traversal order. -/

namespace Lumii.Facet

open Lumii.SphereChart

noncomputable section

def Short (i : Fin 13) (s t : ℝ) : Prop :=
  s ∈ Set.Ioo (stop i.castSucc) (stop i.succ) ∧
  t ∈ Set.Ioo (stop i.castSucc) (stop i.succ) ∧ s < t ∧ t < s + 1

def bend (i : Fin 13) (s t : ℝ) : ℝ :=
  det2 (walk t - walk s) (old (owner i) - walk s)

def Concave (i : Fin 13) : Prop := ∃ s t, Short i s t ∧ 0 < bend i s t

def Convex (i : Fin 13) : Prop := ∃ s t, Short i s t ∧ bend i s t < 0

theorem exists_short (i : Fin 13) : ∃ s t, Short i s t := by
  let a := min (stop i.succ - stop i.castSucc) 1
  have ha : 0 < a :=
    lt_min (sub_pos.mpr (strictMono_stop Fin.castSucc_lt_succ)) zero_lt_one
  have hw : a ≤ stop i.succ - stop i.castSucc := min_le_left _ _
  have hu : a ≤ 1 := min_le_right _ _
  let s := stop i.castSucc + a / 3
  refine ⟨s, s + a / 3, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;>
    dsimp only [s] <;> linarith only [ha, hw, hu]

/-- Every short interior chord gives the same strict sign on a given edge. -/
theorem Short.bend_sign {i : Fin 13} {s t : ℝ} (h : Short i s t) :
    (0 < bend i s t ↔ (owner i).isSome = true) ∧ (bend i s t < 0 ↔ owner i = none) := by
  obtain ⟨hs, ht, hst, hnear⟩ := h
  cases ho : owner i with
  | none =>
    have hn : bend i s t < 0 := by
      rw [bend, ho]
      exact walk_central_right hst hnear
    simp [hn, hn.not_gt]
  | some j =>
    have hs' := arc_support i (Set.Ioo_subset_Icc_self hs)
    have ht' := arc_support i (Set.Ioo_subset_Icc_self ht)
    have hp : 0 < bend i s t := by
      unfold bend
      rw [ho] at hs' ht' ⊢
      exact walk_off_left hst hnear (i := some j) hs' ht'
    simp [hp, hp.not_gt]

theorem concave_iff (i : Fin 13) : Concave i ↔ (owner i).isSome = true := by
  obtain ⟨s, t, h⟩ := exists_short i
  exact ⟨fun ⟨_, _, h', hp⟩ => h'.bend_sign.1.mp hp,
    fun ho => ⟨s, t, h, h.bend_sign.1.mpr ho⟩⟩

theorem convex_iff (i : Fin 13) : Convex i ↔ owner i = none := by
  obtain ⟨s, t, h⟩ := exists_short i
  exact ⟨fun ⟨_, _, h', hn⟩ => h'.bend_sign.2.mp hn,
    fun ho => ⟨s, t, h, h.bend_sign.2.mpr ho⟩⟩

theorem exists_convex : ∃ i, Convex i := ⟨0, (convex_iff 0).mpr rfl⟩

open scoped Classical in
def supports : List (Option (Fin 5)) :=
  ((List.finRange 13).filter fun i => decide (Concave i)).map owner

theorem supports_eq : supports = [some 2, some 1, some 0, some 4, some 3] := by
  classical
  have h : (List.finRange 13).filter (fun i => decide (Concave i)) =
      (List.finRange 13).filter (fun i => (owner i).isSome) := by
    apply List.filter_congr
    intro i _
    simp [concave_iff]
  rw [supports, h]
  decide

def supportCentre (i : Fin supports.length) : Plane := old (supports.get i)

theorem support_reindex :
    ∃ e : Fin supports.length ≃ Fin 5, ∀ i, supportCentre i = peripheral (e i) := by
  have h : ∀ i : Fin supports.length, ∃ j : Fin 5, supports.get i = some j := by
    rw [supports_eq]
    decide
  choose f hf using h
  have hn : supports.Nodup := by rw [supports_eq]; decide
  have hb : Function.Bijective f := by
    rw [Fintype.bijective_iff_injective_and_card, Fintype.card_fin, Fintype.card_fin]
    refine ⟨fun i j hij => hn.injective_get ?_, by rw [supports_eq]; rfl⟩
    rw [hf, hf, hij]
  refine ⟨Equiv.ofBijective f hb, fun i => ?_⟩
  rw [supportCentre, hf]
  rfl

theorem support_dist_gt_two {i j : Fin supports.length} (hne : i ≠ j) :
    2 < dist (supportCentre i) (supportCentre j) := by
  obtain ⟨e, he⟩ := support_reindex
  rw [he, he]
  exact peripheral_dist_gt_two (e.injective.ne hne)

theorem supportCentre_injective : Function.Injective supportCentre := by
  intro i j h
  by_contra hne
  have hd := support_dist_gt_two hne
  rw [h, dist_self] at hd
  norm_num at hd

theorem support_bot : diskGraph supportCentre = ⊥ := by
  ext i j
  rw [SimpleGraph.bot_adj, iff_false]
  rintro ⟨hne, x, hi, hj⟩
  apply (support_dist_gt_two hne).not_ge
  refine (dist_triangle _ x _).trans ?_
  rw [dist_comm (supportCentre i) x]
  linarith only [hi, hj]

theorem support_five_components : Nat.card (diskGraph supportCentre).ConnectedComponent = 5 := by
  have hb : Function.Bijective (⊥ : SimpleGraph (Fin supports.length)).connectedComponentMk :=
    ⟨fun _ _ h => SimpleGraph.reachable_bot.mp (SimpleGraph.ConnectedComponent.eq.mp h),
      Quot.mk_surjective⟩
  rw [support_bot, ← Nat.card_eq_of_bijective _ hb, Nat.card_fin, supports_eq]
  rfl

theorem support_three_f_edges :
    (Finset.univ.filter fun i => 2 < dist (supportCentre i) added).card = 3 := by
  obtain ⟨e, he⟩ := support_reindex
  refine Eq.trans (Finset.card_equiv e ?_) three_f_edges
  intro i
  simp only [Finset.mem_filter, Finset.mem_univ, he]

end
end Lumii.Facet
