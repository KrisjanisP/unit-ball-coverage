import Lumii.Localize.Jobs

/-! Local jobs share one incumbent. A job that cannot improve it needs no witness. -/

open Lumii.Driver.Consensus Lumii.SphereChart
namespace Lumii.Localize

variable {I X : Type} [DecidableEq I]

/-- Process the schedule from left to right. An improvement records only the
count inside the current job, not a recount on all labels. -/
inductive SharedRun (g : X → Finset I) : X → ℕ → List (Finset I) → X → ℕ → Prop
  | done {y c} : SharedRun g y c [] y c
  | skip {y c S L x m} (bound : ∀ t, (g t ∩ S).card ≤ c)
      (tail : SharedRun g y c L x m) : SharedRun g y c (S :: L) x m
  | improve {y c S L x m} (z : X) (gain : c < (g z ∩ S).card)
      (bound : ∀ t, (g t ∩ S).card ≤ (g z ∩ S).card)
      (tail : SharedRun g z (g z ∩ S).card L x m) : SharedRun g y c (S :: L) x m

/-- The starting count may underestimate the incumbent's global score. -/
theorem SharedRun.invariant {g : X → Finset I} {y x : X} {c m : ℕ} {L : List (Finset I)}
    (h : SharedRun g y c L x m) (hy : c ≤ (g y).card) :
    c ≤ m ∧ (∀ S ∈ L, ∀ t, (g t ∩ S).card ≤ m) ∧ (m = c → x = y) ∧ m ≤ (g x).card := by
  induction h with
  | done => exact ⟨le_rfl, by simp, fun _ => rfl, hy⟩
  | skip bound _ ih =>
    obtain ⟨hle, hL, heq, hx⟩ := ih hy
    exact ⟨hle, List.forall_mem_cons.mpr ⟨fun t => (bound t).trans hle, hL⟩, heq, hx⟩
  | improve z gain bound _ ih =>
    obtain ⟨hle, hL, _, hx⟩ := ih (Finset.card_le_card Finset.inter_subset_left)
    have hlt := gain.trans_le hle
    exact ⟨hlt.le, List.forall_mem_cons.mpr ⟨fun t => (bound t).trans hle, hL⟩,
      fun he => (hlt.ne he.symm).elim, hx⟩

theorem SharedRun.optimal {g : X → Finset I} {y x : X} {m : ℕ} {L : List (Finset I)}
    (h : SharedRun g y (g y).card L x m) (hr : retains g (g y).card L.toFinset) :
    m = (g x).card ∧ (∀ t, (g t).card ≤ m) ∧ (m = (g y).card → x = y) := by
  obtain ⟨hy, hL, heq, hx⟩ := h.invariant le_rfl
  have hmax (t : X) : (g t).card ≤ m := by
    rcases le_or_gt (g t).card (g y).card with ht | ht
    · exact ht.trans hy
    obtain ⟨S, hS, hs⟩ := hr t ht
    have hb := hL S (List.mem_toFinset.mp hS) t
    rwa [Finset.inter_eq_left.mpr hs] at hb
  exact ⟨le_antisymm hx (hmax x), hmax, heq⟩

/-- Mathematical existence of a run, not termination of a local search program. -/
theorem exists_sharedRun [Finite I] (g : X → Finset I) (y : X) (c : ℕ) (L : List (Finset I)) :
    ∃ x m, SharedRun g y c L x m := by
  induction L generalizing y c with
  | nil => exact ⟨y, c, .done⟩
  | cons S L ih =>
    obtain ⟨_, ⟨z, rfl⟩, hz⟩ := Set.exists_max_image (Set.range g)
      (fun T => (T ∩ S).card) (Set.toFinite _) ⟨_, Set.mem_range_self y⟩
    have bound (t : X) := hz _ (Set.mem_range_self t)
    rcases le_or_gt (g z ∩ S).card c with h | h
    · obtain ⟨x, m, tail⟩ := ih y c
      exact ⟨x, m, .skip (fun t => (bound t).trans h) tail⟩
    · obtain ⟨x, m, tail⟩ := ih z (g z ∩ S).card
      exact ⟨x, m, .improve z h bound tail⟩

variable {n : ℕ}

/-- Any order and repetitions are allowed, with jobs fixed at the seed score. -/
theorem jobs_shared_optimal (a : Method) (v : Fin n → Space) {r : ℝ} (hr : 0 < r)
    (y : Space) (L : List (Finset (Fin n))) (hL : L.toFinset = jobs a v r (hits v r y).card)
    {x : Space} {m : ℕ} (h : SharedRun (hits v r) y (hits v r y).card L x m) :
    m = (hits v r x).card ∧ (∀ t, (hits v r t).card ≤ m) ∧ (m = (hits v r y).card → x = y) := by
  apply h.optimal
  rw [hL]
  exact jobs_retain a v hr _

theorem jobs_shared_attained (a : Method) (v : Fin n → Space) {r : ℝ} (hr : 0 < r)
    (y : Space) (L : List (Finset (Fin n))) (hL : L.toFinset = jobs a v r (hits v r y).card) :
    ∃ x m, SharedRun (hits v r) y (hits v r y).card L x m ∧
      m = (hits v r x).card ∧ (∀ t, (hits v r t).card ≤ m) ∧ (m = (hits v r y).card → x = y) := by
  obtain ⟨x, m, h⟩ := exists_sharedRun (hits v r) y (hits v r y).card L
  exact ⟨x, m, h, jobs_shared_optimal a v hr y L hL h⟩

end Lumii.Localize
