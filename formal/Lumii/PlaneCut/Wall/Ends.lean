import Lumii.PlaneCut.Wall.Fibre

/-! All wall stops in the open parent become vertices. Only an isolated
token can require an extra cut, and a stop cuts at most one such token. -/

namespace Lumii.PlaneCut.Wall
noncomputable section
open scoped Classical
open Set

theorem breaks_card (c : Trapezoid) (H : Finset Key) :
    (breaks c H).card ≤ (marks c H).card + 2 * (walls c H).card := by
  let extra := (tokens c H ×ˢ columns c H).filter fun z =>
    0 ≤ rad z.1 z.2 ∧ lone c H z.2 z.1 ∧ (z.2,z.1.height z.2) ∈ ends c H
  have he : (ends c H).card ≤ 2 * (walls c H).card := by
    calc
      (ends c H).card ≤ ∑ w ∈ walls c H, ({(w.1,w.2.1),(w.1,w.2.2)} : Finset (ℝ × ℝ)).card :=
        Finset.card_biUnion_le
      _ ≤ ∑ _w ∈ walls c H, 2 := by
        apply Finset.sum_le_sum
        intro w hw
        exact (Finset.card_insert_le _ _).trans (by simp)
      _ = 2 * (walls c H).card := by simp [Nat.mul_comm]
  have hi : extra.card ≤ (ends c H).card := by
    apply Finset.card_le_card_of_injOn (fun z : Side × ℝ => (z.2,z.1.height z.2))
    · intro z hz
      exact (Finset.mem_filter.mp hz).2.2.2
    · intro a ha b hb eq
      have aa := Finset.mem_filter.mp ha
      have bb := Finset.mem_filter.mp hb
      have ax := congrArg Prod.fst eq
      have ay := congrArg Prod.snd eq
      dsimp only at ax ay
      have bs := (Finset.mem_product.mp bb.1).1
      have hr := bb.2.1
      have hs : a.1 = b.1 := aa.2.2.1 b.1 bs (by simpa [← ax] using hr) (by simpa [ax] using ay)
      exact Prod.ext hs ax
  calc
    (breaks c H).card ≤ (marks c H).card + extra.card := Finset.card_union_le _ _
    _ ≤ (marks c H).card + 2 * (walls c H).card := Nat.add_le_add_left (hi.trans he) _

theorem nodes_card (c : Trapezoid) (H : Finset Key) :
    (nodes c H).card ≤ (breaks c H).card := by
  exact Finset.card_image_le.trans (Finset.card_filter_le _ _)

theorem stop_node {c : Trapezoid} {H : Finset Key} {x y : ℝ}
    (he : (x,y) ∈ ends c H) (hy : c.band.lower x < y)
    (hu : y < c.band.upper x) : (x,y) ∈ nodes c H := by
  obtain ⟨w, hw, hmem⟩ := Finset.mem_biUnion.mp he
  have wi := wall_iff.mp hw
  have lev : y ∈ levels c H x := by
    have g := Finset.mem_product.mp (Finset.mem_filter.mp wi.2.2.1).1
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with e | e
    · have ex := congrArg Prod.fst e
      have ey := congrArg Prod.snd e
      dsimp only at ex ey
      simpa [← ex, ← ey] using g.1
    · have ex := congrArg Prod.fst e
      have ey := congrArg Prod.snd e
      dsimp only at ex ey
      simpa [← ex, ← ey] using g.2
  obtain ⟨s, hs, hsy⟩ := level_iff.mp lev
  have hx : x ∈ columns c H ∧ x ∈ Ioo c.band.lo c.band.hi := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with e | e <;> have ex := congrArg Prod.fst e <;>
      dsimp only at ex <;> simpa [← ex] using And.intro wi.1 wi.2.1
  have ins : inside c H s x := ⟨hs.token, hx.2, hs.active, hsy ▸ hy, hsy ▸ hu⟩
  have br : (s,x) ∈ breaks c H := by
    by_cases hm : (s,x) ∈ marks c H
    · exact Finset.mem_union_left _ hm
    · have info := inner_info ins
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨hs.token,hx.1⟩, hs.active,
          hs.alone hx.2 hm info.2.1 info.2.2, by simpa [hsy] using he⟩)
  exact Finset.mem_image.mpr ⟨(s,x), Finset.mem_filter.mpr ⟨br,ins⟩, by simp [hsy]⟩

end
end Lumii.PlaneCut.Wall
