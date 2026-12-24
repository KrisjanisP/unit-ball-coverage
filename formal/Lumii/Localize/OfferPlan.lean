import Lumii.Localize.OfferEdge

/-! The compiled plan offers every pair contact with its true score. -/

namespace Lumii.Localize.Profile

open Lumii.SphereChart Lumii.PlaneCut Lumii.PlanarCandidates Lumii.WeightScript Lumii.ScoreBound
open private Lumii.WeightScript.traverse from Lumii.WeightPlan

theorem mem_batch {X I A : Type} (L : List A) (f : A → Code X I) (w : I → ℝ) (b : ℝ)
    (u : X × ℝ) :
    u ∈ offers (Code.batch L f) w b ↔ ∃ a ∈ L, u ∈ offers (f a) w b := by
  unfold Code.batch
  induction L with
  | nil => simp [offers]
  | cons a L ih => simp [offers, ih]

private theorem traverse_accounts {X ι : Type} (tag : Plane → X) (P : Plan ι) (w v : Weight)
    {n : ℕ} {i : ι} (F : Finset Key) (b : ℝ) (h : Ready P n i) :
    Accounts tag (P.cell i) F (fun x => b + realScore F w v x)
      (offers (Lumii.WeightScript.traverse tag P n i F) (pack w v) b) := by
  classical
  induction n generalizing i F b with
  | zero =>
    rw [Lumii.WeightScript.traverse]
    simp only [Accounts, mem_batch, Listing.mem, leafPoints, Finset.mem_filter, offers,
      pointExpr_eval, List.mem_singleton]
    constructor
    · rintro u ⟨x, ⟨_, hx⟩, he⟩
      exact ⟨x, hx, he⟩
    · rintro x hx ⟨k, hk, l, hl, hne, hkt, hlt⟩
      refine ⟨x, ⟨?_, hx⟩, rfl⟩
      simp only [witnesses, Finset.mem_insert, Finset.mem_union, Finset.mem_biUnion]
      exact Or.inr (Or.inr ⟨k, hk, l, hl, mem_pairPoints_of_on hne hkt hlt⟩)
  | succ n ih =>
    obtain ⟨split, ready⟩ := h
    have child (c : ι) (hc : c ∈ P.children i) :
        Accounts tag (P.cell c) F (fun x => b + realScore F w v x)
          (offers (Lumii.WeightScript.traverse tag P n c (conflicts F (P.cell c))) (pack w v)
            (b + realScore (F \ conflicts F (P.cell c)) w v (P.probe c))) := by
      obtain ⟨_, connected, hz⟩ := split.child c hc
      obtain ⟨sound, cover⟩ := ih (conflicts F (P.cell c))
        (b + realScore (F \ conflicts F (P.cell c)) w v (P.probe c)) (ready c hc)
      simp only [Accounts]
      constructor
      · intro u hu
        obtain ⟨x, hx, he⟩ := sound u hu
        refine ⟨x, hx, ?_⟩
        rw [child_score w v connected hz hx, ← add_assoc]
        exact he
      · rintro x hx ⟨k, hk, l, hl, hne, hkt, hlt⟩
        rw [child_score w v connected hz hx, ← add_assoc]
        exact cover x hx ⟨k, Finset.mem_filter.mpr ⟨hk, x, hx, hkt⟩,
          l, Finset.mem_filter.mpr ⟨hl, x, hx, hlt⟩, hne, hkt, hlt⟩
    rw [Lumii.WeightScript.traverse]
    simp only [Accounts, offers, List.mem_append, mem_batch, pointExpr_eval]
    constructor
    · rintro u (⟨a, ha, hu⟩ | ⟨c, hc, hu⟩)
      · obtain ⟨x, hx, he⟩ := (feature_accounts tag F w v b a).1 u hu
        exact ⟨x, (split.cover x).mpr (Or.inl ⟨a, ha, hx⟩), he⟩
      · obtain ⟨x, hx, he⟩ := (child c hc).1 u hu
        exact ⟨x, (split.cover x).mpr (Or.inr ⟨c, hc, hx⟩), he⟩
    · intro x hx hit
      rcases (split.cover x).mp hx with ⟨a, ha, hxa⟩ | ⟨c, hc, hxc⟩
      · exact Or.inl ⟨a, ha, (feature_accounts tag F w v b a).2 x hxa hit⟩
      · exact Or.inr ⟨c, hc, (child c hc).2 x hxc hit⟩

private theorem root_accounts {X ι : Type} (tag : Plane → X) {B : Builder ι} (hb : Builds B)
    (S : Finset Key) (hp : Positive S) (w v : Weight) (b : ℝ) (n : ℕ) :
    Accounts tag Set.univ S (fun x => b + realScore S w v x)
      ((tag (point (boxRadius S) (boxRadius S)), b + ∑ k ∈ S, v k) ::
        offers (Lumii.WeightScript.traverse tag B.plan n (B.start S) S) (pack w v) b) := by
  have encl : ∀ k ∈ S, ∀ x : Plane, ‖x - k.1‖ ^ 2 ≤ k.2 → x ∈ B.plan.cell (B.start S) := by
    simpa only [Builder.plan, Builder.start, hb.root _ (boxRadius_pos S)] using box_encloses S
  obtain ⟨sound, cover⟩ := traverse_accounts tag B.plan w v S b
    (Builder.ready hb hp (Builder.start_record hb.toDraws hp) n)
  simp only [Accounts]
  constructor
  · intro u hu
    rcases List.mem_cons.mp hu with rfl | hu
    · let z := point (boxRadius S) (boxRadius S)
      have hz : z ∉ B.plan.cell (B.start S) := by
        simp [z, Builder.plan, Builder.start, hb.root _ (boxRadius_pos S), box, point]
      refine ⟨z, Set.mem_univ _, ?_⟩
      rw [score_off w v (fun k hk => lt_of_not_ge (fun he => hz (encl k hk z he)))]
    · obtain ⟨x, _, he⟩ := sound u hu
      exact ⟨x, Set.mem_univ _, he⟩
  · intro x _ hit
    refine List.mem_cons_of_mem _ (cover x ?_ hit)
    obtain ⟨k, hk, _, _, _, hkt, _⟩ := hit
    exact encl k hk x hkt.le

theorem plan_accounts {X : Type} (tag : Plane → X) (S : Finset Key) (hp : Positive S)
    (w v : Weight) (b : ℝ) :
    Accounts tag Set.univ S (fun x => b + realScore S w v x)
      (offers (plan tag S) (pack w v) b) := by
  unfold plan
  split
  · rename_i h
    subst S
    simp only [Accounts, offers, realScore, Finset.sum_empty, add_zero, List.mem_singleton]
    exact ⟨fun _ hu => ⟨0, Set.mem_univ _, hu⟩, by simp [Contact]⟩
  · simp only [offers, Expr.eval_sum, Expr.eval, pack, Bool.false_eq_true, ite_false,
      List.singleton_append]
    exact root_accounts tag Stopped.builds S hp w v b _

end Lumii.Localize.Profile
