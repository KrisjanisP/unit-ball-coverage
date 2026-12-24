import Mathlib

/-!
An open-edge sweep for a sum of contributions. Each contribution is constant
between its own events. Its value at an event need not agree with either
one-sided value. The search keeps a point as well as its score.
-/

open Set

namespace Lumii.PlaneCut
noncomputable section

variable {X : Type*}

/-- In a tie retain the first attaining point. -/
def best (p q : X × ℝ) : X × ℝ := if p.2 < q.2 then q else p

theorem best_cases (p q : X × ℝ) : best p q = p ∨ best p q = q := by
  unfold best
  split <;> simp

theorem left_le_best (p q : X × ℝ) : p.2 ≤ (best p q).2 := by
  unfold best
  split <;> simp_all [le_of_lt]

theorem right_le_best (p q : X × ℝ) : q.2 ≤ (best p q).2 := by
  unfold best
  split <;> simp_all

def Maximizes (R : Set X) (D : X → ℝ) (p : X × ℝ) : Prop :=
  p.1 ∈ R ∧ p.2 = D p.1 ∧ ∀ x ∈ R, D x ≤ p.2

namespace Sweep

variable {K : Type*}

def events (S : Finset K) (hits : K → Finset ℝ) : Finset ℝ := S.biUnion hits

def tied (S : Finset K) (hits : K → Finset ℝ) (t : ℝ) : Finset K :=
  S.filter fun k => t ∈ hits k

/-- Number of incidences, counting simultaneous events with multiplicity. -/
theorem incidence_count (S : Finset K) (hits : K → Finset ℝ) :
    ∑ t ∈ events S hits, (tied S hits t).card = ∑ k ∈ S, (hits k).card := by
  classical
  calc
    _ = ∑ t ∈ events S hits, ∑ k ∈ S, if t ∈ hits k then 1 else 0 := by
      simp [Finset.sum_boole, tied]
    _ = ∑ k ∈ S, ∑ t ∈ events S hits, if t ∈ hits k then 1 else 0 :=
      Finset.sum_comm
    _ = _ := by
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.sum_boole]
      have h : (events S hits).filter (· ∈ hits k) = hits k := by
        ext t
        exact Finset.mem_filter.trans ⟨And.right, fun ht =>
          ⟨Finset.mem_biUnion.mpr ⟨k, hk, ht⟩, ht⟩⟩
      simp [h]

def score (S : Finset K) (f : K → ℝ → ℝ) (b x : ℝ) : ℝ :=
  b + ∑ k ∈ S, f k x

def adjust (f : K → ℝ → ℝ) (G : Finset K) (x y s : ℝ) : ℝ :=
  s + ∑ k ∈ G, (f k y - f k x)

def mid (a b : ℝ) : ℝ := (a + b) / 2

private theorem mid_mem {a b : ℝ} (h : a < b) : mid a b ∈ Ioo a b := by
  unfold mid
  constructor <;> linarith

/-- Only the two corrections for the current group read its keys. Compute
both from the incoming interval, and pass the *following* interval onward. -/
def run (f : K → ℝ → ℝ) (hi : ℝ) : List (ℝ × Finset K) → ℝ → ℝ → ℝ × ℝ
  | [], x, s => (x, s)
  | (t, G) :: rest, x, s =>
    let y := mid t ((rest.head?.map Prod.fst).getD hi)
    best (best (x, s) (t, adjust f G x t s)) (run f hi rest y (adjust f G x y s))

/-- Extensional specification of the sorted groups. -/
def buckets (S : Finset K) (hits : K → Finset ℝ) (ts : List ℝ) : List (ℝ × Finset K) :=
  ts.map fun t => (t, tied S hits t)

def start (S : Finset K) (f : K → ℝ → ℝ) (b lo hi : ℝ) (groups : List (ℝ × Finset K)) :
    ℝ × ℝ :=
  let x := mid lo ((groups.head?.map Prod.fst).getD hi)
  run f hi groups x (score S f b x)

/-- Only contact-free gaps must have constant values. No tie-breaking or
general-position hypothesis is placed on the event itself. -/
def Stable (S : Finset K) (hits : K → Finset ℝ) (f : K → ℝ → ℝ) (lo hi : ℝ) : Prop :=
  ∀ k ∈ S, ∀ a c, lo ≤ a → c ≤ hi → (∀ t ∈ hits k, t ∉ Ioo a c) →
    ∀ x ∈ Ioo a c, ∀ y ∈ Ioo a c, f k x = f k y

variable {S : Finset K} {hits : K → Finset ℝ} {f : K → ℝ → ℝ} {lo hi a : ℝ}
    {ts : List ℝ} {t : ℝ}

private structure Window (S : Finset K) (hits : K → Finset ℝ)
    (lo hi a : ℝ) (ts : List ℝ) : Prop where
  left : lo ≤ a
  valid : a < hi
  bounds : ∀ t ∈ ts, t ∈ Ioo a hi
  sorted : ts.Pairwise (· < ·)
  cover : ∀ k ∈ S, ∀ t ∈ hits k, t ∈ Ioo a hi → t ∈ ts

private theorem Window.tail (w : Window S hits lo hi a (t :: ts)) :
    Window S hits lo hi t ts := by
  have ht := w.bounds t (by simp)
  obtain ⟨hl, hs⟩ := List.pairwise_cons.mp w.sorted
  refine ⟨w.left.trans ht.1.le, ht.2, fun u hu =>
    ⟨hl u hu, (w.bounds u (List.mem_cons_of_mem _ hu)).2⟩, hs, ?_⟩
  intro k hk u hu h
  exact (List.mem_cons.mp (w.cover k hk u hu ⟨ht.1.trans h.1, h.2⟩)).resolve_left h.1.ne'

private theorem Window.limits (w : Window S hits lo hi a ts) :
    a < ts.headD hi ∧ ts.headD hi ≤ hi := by
  cases ts with
  | nil => exact ⟨w.valid, le_rfl⟩
  | cons u us =>
    have h := w.bounds u (by simp)
    exact ⟨h.1, h.2.le⟩

private theorem Window.min (w : Window S hits lo hi a ts) {u : ℝ} (hu : u ∈ ts) :
    ts.headD hi ≤ u := by
  cases ts with
  | nil => simp at hu
  | cons v vs =>
    rcases List.mem_cons.mp hu with rfl | hm
    · exact le_rfl
    · exact ((List.pairwise_cons.mp w.sorted).1 _ hm).le

private theorem gap_eq (h : Stable S hits f lo hi) (b : ℝ)
    (w : Window S hits lo hi a ts) {x y : ℝ}
    (hx : x ∈ Ioo a (ts.headD hi)) (hy : y ∈ Ioo a (ts.headD hi)) :
    score S f b x = score S f b y := by
  refine congrArg (b + ·) (Finset.sum_congr rfl fun k hk =>
    h k hk a _ w.left w.limits.2 ?_ x hx y hy)
  intro u hu hiu
  exact hiu.2.not_ge (w.min (w.cover k hk u hu ⟨hiu.1, hiu.2.trans_le w.limits.2⟩))

private theorem update_eq (h : Stable S hits f lo hi) (b : ℝ)
    (w : Window S hits lo hi a (t :: ts)) {x y : ℝ}
    (hx : x ∈ Ioo a t) (hy : y ∈ Ioo a (ts.headD hi)) :
    adjust f (tied S hits t) x y (score S f b x) = score S f b y := by
  have hlim := w.tail.limits
  have hsum : ∑ k ∈ tied S hits t, (f k y - f k x) = ∑ k ∈ S, (f k y - f k x) := by
    refine Finset.sum_subset (Finset.filter_subset _ _) ?_
    intro k hk hnot
    apply sub_eq_zero.mpr
    refine h k hk a _ w.left hlim.2 ?_ y hy x ⟨hx.1, hx.2.trans hlim.1⟩
    intro u hu hiu
    have hm := w.cover k hk u hu ⟨hiu.1, hiu.2.trans_le hlim.2⟩
    rcases List.mem_cons.mp hm with rfl | hm
    · exact hnot (Finset.mem_filter.mpr ⟨hk, hu⟩)
    · exact hiu.2.not_ge (w.tail.min hm)
  unfold adjust score
  rw [hsum, Finset.sum_sub_distrib]
  ring

private theorem head_buckets (S : Finset K) (hits : K → Finset ℝ) (ts : List ℝ) (hi : ℝ) :
    ((buckets S hits ts).head?.map Prod.fst).getD hi = ts.headD hi := by
  cases ts <;> rfl

private theorem run_spec (h : Stable S hits f lo hi) (b : ℝ)
    (w : Window S hits lo hi a ts) {x s : ℝ}
    (hx : x ∈ Ioo a (ts.headD hi)) (hs : s = score S f b x) :
    Maximizes (Ioo a hi) (score S f b) (run f hi (buckets S hits ts) x s) := by
  induction ts generalizing a x s with
  | nil =>
    exact ⟨hx, hs, fun u hu => (gap_eq h b w hu hx).le.trans hs.ge⟩
  | cons t ts ih =>
    change x ∈ Ioo a t at hx
    have ht := w.bounds t (by simp)
    have hlim := w.tail.limits
    let y := mid t (ts.headD hi)
    have hy : y ∈ Ioo t (ts.headD hi) := mid_mem hlim.1
    have atEvent : adjust f (tied S hits t) x t s = score S f b t :=
      hs.symm ▸ update_eq h b w hx ⟨ht.1, hlim.1⟩
    have after : adjust f (tied S hits t) x y s = score S f b y :=
      hs.symm ▸ update_eq h b w hx ⟨ht.1.trans hy.1, hy.2⟩
    let p : ℝ × ℝ := (x, s)
    let q : ℝ × ℝ := (t, adjust f (tied S hits t) x t s)
    let r := run f hi (buckets S hits ts) y (adjust f (tied S hits t) x y s)
    obtain ⟨hr, he, hm⟩ : Maximizes (Ioo t hi) (score S f b) r := ih w.tail hy after
    change Maximizes _ _ (run _ _ ((t, tied S hits t) :: buckets S hits ts) _ _)
    rw [run, head_buckets]
    change Maximizes _ _ (best (best p q) r)
    have ok : ∀ z, z = p ∨ z = q ∨ z = r → z.1 ∈ Ioo a hi ∧ z.2 = score S f b z.1 := by
      rintro _ (rfl | rfl | rfl)
      · exact ⟨⟨hx.1, hx.2.trans ht.2⟩, hs⟩
      · exact ⟨ht, atEvent⟩
      · exact ⟨⟨ht.1.trans hr.1, hr.2⟩, he⟩
    have hb := ok (best (best p q) r) (by
      rcases best_cases (best p q) r with hh | hh
      · rw [hh]
        exact (best_cases p q).imp_right Or.inl
      · exact Or.inr (Or.inr hh))
    refine ⟨hb.1, hb.2, ?_⟩
    intro u hu
    rcases lt_trichotomy u t with hut | rfl | htu
    · exact (gap_eq h b w ⟨hu.1, hut⟩ hx).le.trans
        (hs.ge.trans ((left_le_best p q).trans (left_le_best _ r)))
    · exact atEvent.ge.trans ((right_le_best p q).trans (left_le_best _ r))
    · exact (hm u ⟨htu, hu.2⟩).trans (right_le_best _ r)

/-- Every sorted sequence of the exact groups yields an attaining point
strictly inside the edge. This includes the empty event stream. -/
theorem start_spec (h : Stable S hits f lo hi) (b : ℝ) (hlt : lo < hi)
    (hint : ∀ k ∈ S, ∀ u ∈ hits k, u ∈ Ioo lo hi)
    (hs : ts.Pairwise (· < ·)) (hm : ∀ u, u ∈ ts ↔ u ∈ events S hits) :
    Maximizes (Ioo lo hi) (score S f b) (start S f b lo hi (buckets S hits ts)) := by
  have w : Window S hits lo hi lo ts := by
    refine ⟨le_rfl, hlt, ?_, hs, fun k hk u hu _ =>
      (hm u).mpr (Finset.mem_biUnion.mpr ⟨k, hk, hu⟩)⟩
    intro u hu
    obtain ⟨k, hk, hu⟩ := Finset.mem_biUnion.mp ((hm u).mp hu)
    exact hint k hk u hu
  unfold start
  rw [head_buckets]
  exact run_spec h b w (mid_mem w.limits.1) rfl

end Sweep
end
end Lumii.PlaneCut
