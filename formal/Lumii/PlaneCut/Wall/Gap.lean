import Lumii.PlaneCut.Run

/-!
Use both parent bounds and both branches of every sampled circle.
Sharing a branch with the parent gives just one token. A gap continues
across a column only when its two bounds are regular and no third token
touches even the closed vertical interval between them.
-/

open Set Filter Topology Lumii.SphereChart

namespace Lumii.PlaneCut.Wall
noncomputable section
open scoped Classical

def tokens (c : Trapezoid) (H : Finset Key) : Finset Side :=
  insert c.bottom (insert c.top ((H ×ˢ Finset.univ).image fun t => Side.arc t.1 t.2))

theorem mem_tokens {c : Trapezoid} {H : Finset Key} {s : Side} :
    s ∈ tokens c H ↔ s = c.bottom ∨ s = c.top ∨ ∃ k ∈ H, ∃ u, s = Side.arc k u := by
  simp only [tokens, Finset.mem_insert, Finset.mem_image, Finset.mem_product,
    Prod.exists, Finset.mem_univ, and_true]
  grind

theorem tokens_card (c : Trapezoid) (H : Finset Key) :
    (tokens c H).card ≤ 2 * H.card + 2 := by
  unfold tokens
  apply (Finset.card_insert_le _ _).trans
  apply Nat.succ_le_succ
  apply (Finset.card_insert_le _ _).trans
  apply Nat.succ_le_succ
  exact Finset.card_image_le.trans (by simp [mul_comm])

def rad : Side → ℝ → ℝ
  | .flat _, _ => 1
  | .arc k _, x => k.2 - (x - k.1 0)^2

theorem rad_cont (s : Side) : Continuous (rad s) := by
  cases s <;> unfold rad <;> fun_prop

theorem height_cont (s : Side) : Continuous s.height := by
  cases s with
  | flat => exact continuous_const
  | arc k u =>
    change Continuous (fun t => k.1 1 + (if u then 1 else -1) * Real.sqrt (k.2 - (t-k.1 0)^2))
    fun_prop

theorem rad_pos {c : Trapezoid} {s : Side} {x : ℝ} (hs : s.defined c.band)
    (hx : x ∈ Ioo c.band.lo c.band.hi) : 0 < rad s x := by
  cases s with
  | flat => exact one_pos
  | arc k _ => exact branch_positive (s := k) hs hx

abbrev Gap := Side × Side

def clear (g : Gap) (s : Side) (x : ℝ) : Prop :=
  s ≠ g.1 → s ≠ g.2 → 0 ≤ rad s x → s.height x < g.1.height x ∨ g.2.height x < s.height x

structure Good (c : Trapezoid) (H : Finset Key) (g : Gap) (x : ℝ) : Prop where
  left : g.1 ∈ tokens c H
  right : g.2 ∈ tokens c H
  within : x ∈ Ioo c.band.lo c.band.hi
  lo : 0 < rad g.1 x
  hi : 0 < rad g.2 x
  between : g.1.height x < g.2.height x
  lower : g.1 = c.bottom ∨ c.band.lower x < g.1.height x
  upper : g.2 = c.top ∨ g.2.height x < c.band.upper x
  empty : ∀ s ∈ tokens c H, clear g s x

def domain (c : Trapezoid) (H : Finset Key) (g : Gap) := {x | Good c H g x}

variable {c : Trapezoid} {H : Finset Key} {g f : Gap} {x : ℝ}

private theorem persists {a b : ℝ → ℝ} (ha : Continuous a) (hb : Continuous b)
    (h : a x < b x) : ∀ᶠ y in 𝓝 x, a y < b y := (isOpen_lt ha hb).mem_nhds h

theorem domain_open (c : Trapezoid) (H : Finset Key) (g : Gap) :
    IsOpen (domain c H g) := by
  refine isOpen_iff_mem_nhds.mpr ?_
  intro x hx
  change Good c H g x at hx
  have hl : ∀ᶠ y in 𝓝 x, g.1 = c.bottom ∨ c.band.lower y < g.1.height y := by
    rcases hx.lower with h | h
    · exact Eventually.of_forall fun _ => Or.inl h
    · exact (persists c.band.lower_cont (height_cont _) h).mono fun _ hy => Or.inr hy
  have hu : ∀ᶠ y in 𝓝 x, g.2 = c.top ∨ g.2.height y < c.band.upper y := by
    rcases hx.upper with h | h
    · exact Eventually.of_forall fun _ => Or.inl h
    · exact (persists (height_cont _) c.band.upper_cont h).mono fun _ hy => Or.inr hy
  have hc : ∀ᶠ y in 𝓝 x, ∀ s ∈ tokens c H, clear g s y := by
    apply (eventually_all_finset _).mpr
    intro s hs
    by_cases h1 : s = g.1
    · exact Eventually.of_forall fun _ h => (h h1).elim
    by_cases h2 : s = g.2
    · exact Eventually.of_forall fun _ _ h => (h h2).elim
    rcases lt_or_ge (rad s x) 0 with h | h
    · filter_upwards [persists (rad_cont s) continuous_const h] with y hy
      exact fun _ _ hn => (hy.not_ge hn).elim
    rcases hx.empty s hs h1 h2 h with h | h
    · filter_upwards [persists (height_cont _) (height_cont _) h] with y hy
      exact fun _ _ _ => Or.inl hy
    · filter_upwards [persists (height_cont _) (height_cont _) h] with y hy
      exact fun _ _ _ => Or.inr hy
  filter_upwards [isOpen_Ioo.mem_nhds hx.within, persists continuous_const (rad_cont _) hx.lo,
    persists continuous_const (rad_cont _) hx.hi, persists (height_cont _) (height_cont _) hx.between,
    hl, hu, hc] with y hy lo hi h l u d
  exact ⟨hx.left, hx.right, hy, lo, hi, h, l, u, d⟩

theorem Good.bounds (h : Good c H g x) :
    c.band.lower x ≤ g.1.height x ∧ g.2.height x ≤ c.band.upper x := by
  constructor
  · rcases h.lower with he | he
    · rw [c.lower, he]
    · exact he.le
  · rcases h.upper with he | he
    · rw [c.upper, he]
    · exact he.le

theorem Good.only (h : Good c H g x) {s : Side} (hs : s ∈ tokens c H) (hr : 0 ≤ rad s x)
    (h1 : g.1.height x ≤ s.height x) (h2 : s.height x ≤ g.2.height x) :
    s = g.1 ∨ s = g.2 := by
  by_contra! hn
  exact (h.empty s hs hn.1 hn.2 hr).elim h1.not_gt h2.not_gt

theorem Good.unique (h : Good c H g x) (j : Good c H f x)
    (h1 : g.1.height x < f.2.height x) (h2 : f.1.height x < g.2.height x) : g = f := by
  have a : ∀ {i j : Gap}, Good c H i x → Good c H j x →
      j.1.height x < i.2.height x → i.1.height x ≤ j.1.height x → j.1 = i.1 :=
    fun hi hj hx hl => (hi.only hj.left hj.lo.le hl hx.le).resolve_right (by
      intro he; rw [he] at hx; exact lt_irrefl _ hx)
  have b : ∀ {i j : Gap}, Good c H i x → Good c H j x →
      i.1.height x < j.2.height x → j.2.height x ≤ i.2.height x → j.2 = i.2 :=
    fun hi hj hx hl => (hi.only hj.right hj.hi.le hx.le hl).resolve_left (by
      intro he; rw [he] at hx; exact lt_irrefl _ hx)
  exact Prod.ext ((le_total _ _).elim (fun hl => (a h j h2 hl).symm) (a j h h1))
    ((le_total _ _).elim (fun hl => (b h j h1 hl).symm) (b j h h2))

structure Limit (c : Trapezoid) (H : Finset Key) (g : Gap) (x : ℝ) : Prop where
  left : g.1 ∈ tokens c H
  right : g.2 ∈ tokens c H
  distinct : g.1 ≠ g.2
  within : x ∈ Icc c.band.lo c.band.hi
  lo : 0 ≤ rad g.1 x
  hi : 0 ≤ rad g.2 x
  lower : c.band.lower x ≤ g.1.height x
  between : g.1.height x ≤ g.2.height x
  upper : g.2.height x ≤ c.band.upper x
  empty : ∀ s ∈ tokens c H, 0 < rad s x →
    g.1.height x < s.height x → s.height x < g.2.height x → False

theorem gap_limit (hx : x ∈ closure (domain c H g)) : Limit c H g x := by
  obtain ⟨_, h⟩ := (mem_closure_iff_frequently.mp hx).exists
  change Good c H g _ at h
  have le {a b : ℝ → ℝ} (ha : Continuous a) (hb : Continuous b)
      (hl : ∀ y, Good c H g y → a y ≤ b y) : a x ≤ b x :=
    closure_minimal (s := domain c H g) (fun y hy => hl y hy) (isClosed_le ha hb) hx
  refine ⟨h.left, h.right, ?_, ?_, le continuous_const (rad_cont _) (fun _ j => j.lo.le),
    le continuous_const (rad_cont _) (fun _ j => j.hi.le),
    le c.band.lower_cont (height_cont _) (fun _ j => j.bounds.1),
    le (height_cont _) (height_cont _) (fun _ j => j.between.le),
    le (height_cont _) c.band.upper_cont (fun _ j => j.bounds.2), ?_⟩
  · intro he
    have ht := h.between
    rw [he] at ht
    exact lt_irrefl _ ht
  · exact closure_minimal (s := domain c H g) (fun _ j => Ioo_subset_Icc_self j.within)
      isClosed_Icc hx
  · intro s hs hr hl hu
    have he := ((mem_closure_iff_frequently.mp hx).and_eventually
      ((persists continuous_const (rad_cont _) hr).and
        ((persists (height_cont _) (height_cont _) hl).and
          (persists (height_cont _) (height_cont _) hu)))).exists
    obtain ⟨y, hy, hrad, h1, h2⟩ := he
    change Good c H g y at hy
    rcases hy.only hs hrad.le h1.le h2.le with e | e
    · rw [e] at h1; exact lt_irrefl _ h1
    · rw [e] at h2; exact lt_irrefl _ h2

end
end Lumii.PlaneCut.Wall
