import Lumii.PlaneCut.Wall.Fibre

/-! Each blocked gap touches a marked height. A mark has at most one
adjacent gap in either direction. -/

namespace Lumii.PlaneCut.Wall
noncomputable section
open scoped Classical
open Set

theorem blocked_mark {c : Trapezoid} {H : Finset Key} {x : ℝ} {p : ℝ × ℝ}
    (hx : x ∈ Ioo c.band.lo c.band.hi) (hp : p ∈ gaps (levels c H x))
    (hb : blocked c H x p) :
    ∃ s, (s,x) ∈ marks c H ∧ (s.height x = p.1 ∨ s.height x = p.2) := by
  by_contra hm
  have unmarked {s : Side} (he : s.height x = p.1 ∨ s.height x = p.2) :
      (s,x) ∉ marks c H := fun hs => hm ⟨s,hs,he⟩
  have unique {s t : Side} (hs : AtHeight c H x s)
      (he : s.height x = p.1 ∨ s.height x = p.2)
      (ht : t ∈ tokens c H) (hr : 0 ≤ rad t x) (hst : s.height x = t.height x) :
      s = t := by
    by_contra hn
    have ht' := (hs.tied hx (unmarked he) ht hr hst hn).2
    exact hm ⟨t,ht',hst ▸ he⟩
  obtain ⟨hends, hlt, hgap⟩ := Finset.mem_filter.mp hp
  obtain ⟨hlo, hhi⟩ := Finset.mem_product.mp hends
  obtain ⟨a,ha,ea⟩ := level_iff.mp hlo
  obtain ⟨b,hb',eb⟩ := level_iff.mp hhi
  apply hb
  refine ⟨(a,b), Finset.mem_product.mpr ⟨ha.token,hb'.token⟩,
    ⟨ha.token,hb'.token,hx,ha.regular hx (unmarked (Or.inl ea)),
      hb'.regular hx (unmarked (Or.inr eb)),by rwa [ea, eb],?_,?_,?_⟩,ea,eb⟩
  · rcases ha.lower.eq_or_lt with he | he
    · rw [c.lower] at he
      exact Or.inl (unique ha (Or.inl ea) bottom_mem (rad_pos c.bottom_defined hx).le he.symm)
    · exact Or.inr he
  · rcases hb'.upper.eq_or_lt with he | he
    · rw [c.upper] at he
      exact Or.inl (unique hb' (Or.inr eb) top_mem (rad_pos c.top_defined hx).le he)
    · exact Or.inr he
  · intro s hs hsa hsb hr
    by_contra! h
    have hsY : s.height x ∈ levels c H x :=
      level_iff.mpr ⟨s,⟨hs,hr,ha.lower.trans h.1,h.2.trans hb'.upper⟩,rfl⟩
    rcases h.1.eq_or_lt with he | hl
    · exact hsa (unique ha (Or.inl ea) hs hr he).symm
    rcases h.2.eq_or_lt with he | hu
    · exact hsb (unique hb' (Or.inr eb) hs hr he.symm).symm
    exact hgap _ hsY ⟨ea ▸ hl,eb ▸ hu⟩

theorem walls_card (c : Trapezoid) (H : Finset Key) :
    (walls c H).card ≤ 2 * (marks c H).card := by
  let T := (Finset.univ : Finset Bool) ×ˢ marks c H
  have hcard : T.card = 2 * (marks c H).card := by
    simp [T, Finset.card_product]
  rw [← hcard]
  apply card_charge (T := T) (fun w t => w.1 = t.2.2 ∧
    t.2.1.height t.2.2 = if t.1 then w.2.2 else w.2.1)
  · intro w hw
    obtain ⟨_,hx,hp,hb⟩ := wall_iff.mp hw
    obtain ⟨s,hs,hl | hu⟩ := blocked_mark hx hp hb
    · exact ⟨(false,s,w.1),Finset.mem_product.mpr ⟨Finset.mem_univ _,hs⟩,rfl,hl⟩
    · exact ⟨(true,s,w.1),Finset.mem_product.mpr ⟨Finset.mem_univ _,hs⟩,rfl,hu⟩
  · rintro z hz w hw ⟨i,s,x⟩ ⟨hzx,hzi⟩ ⟨hwx,hwi⟩
    have he := hzx.trans hwx.symm
    have hz' := (wall_iff.mp hz).2.2.1
    have hw' := (wall_iff.mp hw).2.2.1
    rw [he] at hz'
    have hzl := (Finset.mem_filter.mp hz').2.1
    have hwl := (Finset.mem_filter.mp hw').2.1
    apply Prod.ext he
    cases i with
    | false =>
      have hlow : z.2.1 = w.2.1 := hzi.symm.trans hwi
      exact gaps_unique hz' hw' (by rwa [hlow]) (by rwa [← hlow])
    | true =>
      have hhigh : z.2.2 = w.2.2 := hzi.symm.trans hwi
      exact gaps_unique hz' hw' (by rwa [← hhigh]) (by rwa [hhigh])

end
end Lumii.PlaneCut.Wall
