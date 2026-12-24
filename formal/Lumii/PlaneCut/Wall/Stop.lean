import Lumii.PlaneCut.Wall.Marks

/-!
Why a gap can stop. A limiting branch can lose its radicand or collide.
If neither endpoint token is marked, a third token has to intervene:
either a new extremum in the gap or a contact at a continuing parent side.
-/

open Set

namespace Lumii.PlaneCut.Wall
noncomputable section
open scoped Classical

variable {c : Trapezoid} {H : Finset Key} {g : Gap} {s t : Side} {x : ℝ}

def columns (c : Trapezoid) (H : Finset Key) : Finset ℝ :=
  insert c.band.lo (insert c.band.hi ((marks c H).image Prod.snd))

theorem marked_column (hm : (s,x) ∈ marks c H) : x ∈ columns c H :=
  Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image_of_mem Prod.snd hm))

theorem bottom_mem : c.bottom ∈ tokens c H := mem_tokens.mpr (Or.inl rfl)
theorem top_mem : c.top ∈ tokens c H := mem_tokens.mpr (Or.inr (Or.inl rfl))

theorem sides_lt (hx : x ∈ Ioo c.band.lo c.band.hi) :
    c.bottom.height x < c.top.height x := by
  rw [← c.lower, ← c.upper]
  exact c.band.gap x hx

theorem from_sample (hs : s ∈ tokens c H) (h1 : s ≠ c.bottom) (h2 : s ≠ c.top) :
    ∃ k ∈ H, ∃ u, s = Side.arc k u :=
  ((mem_tokens.mp hs).resolve_left h1).resolve_left h2

def lone (c : Trapezoid) (H : Finset Key) (x : ℝ) (s : Side) : Prop :=
  ∀ t ∈ tokens c H, 0 ≤ rad t x → s.height x = t.height x → s = t

structure AtHeight (c : Trapezoid) (H : Finset Key) (x : ℝ) (s : Side) : Prop where
  token : s ∈ tokens c H
  active : 0 ≤ rad s x
  lower : c.band.lower x ≤ s.height x
  upper : s.height x ≤ c.band.upper x

theorem AtHeight.regular (h : AtHeight c H x s) (hx : x ∈ Ioo c.band.lo c.band.hi)
    (hm : (s,x) ∉ marks c H) : 0 < rad s x := by
  rcases mem_tokens.mp h.token with rfl | rfl | ⟨k,hk,u,rfl⟩
  · exact rad_pos c.bottom_defined hx
  · exact rad_pos c.top_defined hx
  exact h.active.lt_of_ne (fun he => hm (mark_zero hk he.symm))

theorem AtHeight.alone (h : AtHeight c H x s) (hx : x ∈ Ioo c.band.lo c.band.hi)
    (hm : (s,x) ∉ marks c H) (hb : s ≠ c.bottom) (ht : s ≠ c.top) : lone c H x s := by
  obtain ⟨k,hk,u,rfl⟩ := from_sample h.token hb ht
  intro t hs hr he
  by_contra hn
  exact hm (mark_tie hk (h.regular hx hm) hx h.lower h.upper hb ht hs hr hn he)

theorem AtHeight.tied (h : AtHeight c H x s) (hx : x ∈ Ioo c.band.lo c.band.hi)
    (hm : (s,x) ∉ marks c H) (ht : t ∈ tokens c H) (hr : 0 ≤ rad t x)
    (he : s.height x = t.height x) (hn : s ≠ t) :
    (s = c.bottom ∨ s = c.top) ∧ (t,x) ∈ marks c H := by
  have par : s = c.bottom ∨ s = c.top := by
    by_contra! hne
    exact hn (h.alone hx hm hne.1 hne.2 t ht hr he)
  have ht' : AtHeight c H x t := ⟨ht, hr, he ▸ h.lower, he ▸ h.upper⟩
  refine ⟨par, ?_⟩
  by_contra hm'
  have par' : t = c.bottom ∨ t = c.top := by
    by_contra! hne
    exact hn.symm (ht'.alone hx hm' hne.1 hne.2 s h.token h.active he.symm)
  have hlt := sides_lt hx
  rcases par with rfl | rfl <;> rcases par' with rfl | rfl <;> first | exact hn rfl | linarith

theorem Limit.low (h : Limit c H g x) : AtHeight c H x g.1 :=
  ⟨h.left, h.lo, h.lower, h.between.trans h.upper⟩

theorem Limit.high (h : Limit c H g x) : AtHeight c H x g.2 :=
  ⟨h.right, h.hi, h.lower.trans h.between, h.upper⟩

/-- The two inequalities express strict overlap with the limiting gap,
except for equality on the fixed lower or upper parent graph. -/
def intervenes (c : Trapezoid) (g : Gap) (x r : ℝ) : Prop :=
  (g.1.height x < r ∨ (g.1 = c.bottom ∧ g.1.height x = r)) ∧
  (r < g.2.height x ∨ (g.2 = c.top ∧ r = g.2.height x))

def stop (c : Trapezoid) (H : Finset Key) (g : Gap) (x : ℝ) : Prop :=
  (g.1,x) ∈ marks c H ∨ (g.2,x) ∈ marks c H ∨
    ∃ s, (s,x) ∈ marks c H ∧ intervenes c g x (s.height x)

theorem Limit.stop (h : Limit c H g x) (hx : x ∈ Ioo c.band.lo c.band.hi)
    (hn : x ∉ domain c H g) : stop c H g x := by
  by_cases h1 : (g.1,x) ∈ marks c H
  · exact Or.inl h1
  by_cases h2 : (g.2,x) ∈ marks c H
  · exact Or.inr (Or.inl h2)
  have lt : g.1.height x < g.2.height x :=
    h.between.lt_of_ne (fun he => h2 (h.low.tied hx h1 h.right h.hi he h.distinct).2)
  have lb : g.1 = c.bottom ∨ c.band.lower x < g.1.height x := by
    rcases h.lower.eq_or_lt with he | he
    · left
      rw [c.lower] at he
      by_contra hb
      have ht : g.1 ≠ c.top := by
        intro e
        rw [e] at he
        exact (sides_lt hx).ne he
      exact hb (h.low.alone hx h1 hb ht _ bottom_mem (rad_pos c.bottom_defined hx).le he.symm)
    · exact Or.inr he
  have ub : g.2 = c.top ∨ g.2.height x < c.band.upper x := by
    rcases h.upper.eq_or_lt with he | he
    · left
      rw [c.upper] at he
      by_contra ht
      have hb : g.2 ≠ c.bottom := by
        intro e
        rw [e] at he
        exact (sides_lt hx).ne he
      exact ht (h.high.alone hx h2 hb ht _ top_mem (rad_pos c.top_defined hx).le he)
    · exact Or.inr he
  have bad : ¬ ∀ s ∈ tokens c H, clear g s x :=
    fun he => hn ⟨h.left, h.right, hx, h.low.regular hx h1, h.high.regular hx h2, lt, lb, ub, he⟩
  unfold clear at bad
  push Not at bad
  obtain ⟨s, hs, ns, nt, hr, hl, hu⟩ := bad
  right; right
  refine ⟨s, ?_⟩
  have low := h.lower
  have high := h.upper
  rw [c.lower] at low
  rw [c.upper] at high
  rcases hl.eq_or_lt with he | l
  · obtain ⟨p, m⟩ := h.low.tied hx h1 hs hr he ns.symm
    have b := p.resolve_right (by intro e; rw [e] at lt; exact lt.not_ge high)
    exact ⟨m, Or.inr ⟨b,he⟩, Or.inl (he ▸ lt)⟩
  rcases hu.eq_or_lt with he | u
  · obtain ⟨p, m⟩ := h.high.tied hx h2 hs hr he.symm nt.symm
    have b := p.resolve_left (by intro e; rw [e] at lt; exact lt.not_ge low)
    exact ⟨m, Or.inl l, Or.inr ⟨b,he⟩⟩
  have ht : AtHeight c H x s := ⟨hs,hr,h.lower.trans l.le,u.le.trans h.upper⟩
  exact ⟨by_contra fun hm => h.empty s hs (ht.regular hx hm) l u, Or.inl l, Or.inl u⟩

theorem frontier_column (c : Trapezoid) (H : Finset Key) (g : Gap) :
    ∀ x ∈ closure (domain c H g), x ∉ domain c H g → x ∈ columns c H := by
  intro x h hn
  have l := gap_limit h
  rcases l.within.1.eq_or_lt with e | a
  · rw [← e]; exact Finset.mem_insert_self _ _
  rcases l.within.2.eq_or_lt with e | b
  · rw [e]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  rcases l.stop ⟨a,b⟩ hn with hm | hm | ⟨_,hm,_⟩ <;> exact marked_column hm

end
end Lumii.PlaneCut.Wall
