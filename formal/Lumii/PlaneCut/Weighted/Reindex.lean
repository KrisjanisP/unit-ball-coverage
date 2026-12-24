import Lumii.PlaneCut.Batch

/-! Project weighted rows to their distinct keys without changing any
event, correction, tie choice or contribution count. -/

namespace Lumii.PlaneCut.Sweep

noncomputable section
open scoped Classical

theorem start_reindex {A B : Type} [DecidableEq B] (S : Finset A) (f : A → B)
    (hf : Set.InjOn f (↑S : Set A)) (hits : B → Finset ℝ)
    (v : A → ℝ → ℝ) (w : B → ℝ → ℝ)
    (hv : ∀ a ∈ S, ∀ t, v a t = w (f a) t) (b lo hi : ℝ) :
    start S v b lo hi (sortedGroups S (hits ∘ f)) =
      start (S.image f) w b lo hi (sortedGroups (S.image f) hits) ∧
    evaluations (sortedGroups S (hits ∘ f)) = evaluations (sortedGroups (S.image f) hits) := by
  obtain ⟨ts, hts, hmt, hgt⟩ := sortedGroups_spec S (hits ∘ f)
  obtain ⟨us, hus, hmu, hgu⟩ := sortedGroups_spec (S.image f) hits
  have htu : ts = us := hts.eq_of_mem_iff hus fun t => by
    rw [hmt, hmu]
    simp only [Finset.mem_biUnion, Finset.mem_image, Function.comp_apply]
    constructor
    · rintro ⟨a, ha, ht⟩
      exact ⟨f a, ⟨a, ha, rfl⟩, ht⟩
    · rintro ⟨_, ⟨a, ha, rfl⟩, ht⟩
      exact ⟨a, ha, ht⟩
  subst us
  change sortedGroups S (hits ∘ f) = buckets S (hits ∘ f) ts at hgt
  change sortedGroups (S.image f) hits = buckets (S.image f) hits ts at hgu
  rw [hgt, hgu]
  have htied (t : ℝ) : (tied S (hits ∘ f) t).image f = tied (S.image f) hits t := by
    unfold tied
    rw [Finset.filter_image]
    rfl
  have hsub (t : ℝ) : tied S (hits ∘ f) t ⊆ S :=
    Finset.filter_subset _ _
  have hinj (t : ℝ) : Set.InjOn f (↑(tied S (hits ∘ f) t) : Set A) :=
    hf.mono fun _ ha => hsub t ha
  have hscore (x : ℝ) : score S v b x = score (S.image f) w b x := by
    unfold score
    rw [Finset.sum_image hf]
    exact congrArg (b + ·) (Finset.sum_congr rfl fun a ha => hv a ha x)
  have hadjust (t x y s : ℝ) :
      adjust v (tied S (hits ∘ f) t) x y s = adjust w (tied (S.image f) hits t) x y s := by
    unfold adjust
    rw [← htied t, Finset.sum_image (hinj t)]
    exact congrArg (s + ·) (Finset.sum_congr rfl fun a ha => by
      rw [hv a (hsub t ha) x, hv a (hsub t ha) y])
  have hhead {K : Type} (T : Finset K) (H : K → Finset ℝ) (xs : List ℝ) :
      ((buckets T H xs).head?.map Prod.fst).getD hi = xs.headD hi := by
    cases xs <;> rfl
  have hrun (xs : List ℝ) (x s : ℝ) :
      run v hi (buckets S (hits ∘ f) xs) x s =
        run w hi (buckets (S.image f) hits xs) x s := by
    induction xs generalizing x s with
    | nil => rfl
    | cons t xs ih =>
      change run v hi ((t, tied S (hits ∘ f) t) :: buckets S (hits ∘ f) xs) x s =
        run w hi ((t, tied (S.image f) hits t) :: buckets (S.image f) hits xs) x s
      simp only [run, hhead, hadjust, ih]
  have hcard (t : ℝ) : (tied S (hits ∘ f) t).card = (tied (S.image f) hits t).card := by
    rw [← htied, Finset.card_image_of_injOn (hinj t)]
  refine ⟨?_, ?_⟩
  · unfold start
    simp only [hhead, hscore, hrun]
  · clear hgt hgu hmt hmu hts hus
    induction ts with
    | nil => rfl
    | cons t ts ih =>
      change 4 * (tied S (hits ∘ f) t).card + evaluations (buckets S (hits ∘ f) ts) =
        4 * (tied (S.image f) hits t).card + evaluations (buckets (S.image f) hits ts)
      rw [hcard, ih]

end
end Lumii.PlaneCut.Sweep
