import Lumii.Localize.Windows

/-! Capacity of separated streams in a closed window. -/

namespace Lumii.Localize

private theorem unit_span (s : Finset ℝ) (a : ℝ)
    (h : ∀ x ∈ s, a ≤ x ∧ x ≤ a + 1)
    (hg : ∀ x ∈ s, ∀ y ∈ s, x < y → x + 1 < y) : s.card ≤ 1 := by
  refine Finset.card_le_one_iff.mpr fun {x y} hx hy => ?_
  rcases lt_trichotomy x y with hxy | hxy | hxy
  · linarith [h x hx, h y hy, hg x hx y hy hxy]
  · exact hxy
  · linarith [h x hx, h y hy, hg y hy x hx hxy]

private theorem span_succ (n : ℕ) (s : Finset ℝ) (a : ℝ)
    (h : ∀ x ∈ s, a ≤ x ∧ x ≤ a + n + 1)
    (hg : ∀ x ∈ s, ∀ y ∈ s, x < y → x + 1 < y) : s.card ≤ n + 1 := by
  induction n generalizing s a with
  | zero =>
    exact unit_span s a (by simpa using h) hg
  | succ n ih =>
    rw [← Finset.card_filter_add_card_filter_not (s := s) (fun x => x ≤ a + 1),
      Nat.add_comm _ 1]
    apply Nat.add_le_add
    · apply unit_span _ a
      · intro x hx
        obtain ⟨hs, hle⟩ := Finset.mem_filter.mp hx
        exact ⟨(h x hs).1, hle⟩
      · exact fun x hx y hy => hg x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1
    · apply ih _ (a + 1)
      · intro x hx
        obtain ⟨hs, hgt⟩ := Finset.mem_filter.mp hx
        have hu := (h x hs).2
        rw [Nat.cast_succ] at hu
        exact ⟨(lt_of_not_ge hgt).le, by linarith⟩
      · exact fun x hx y hy => hg x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1

theorem six_in_span (s : Finset ℝ) (a : ℝ)
    (h : ∀ x ∈ s, a ≤ x ∧ x ≤ a + 6)
    (hg : ∀ x ∈ s, ∀ y ∈ s, x < y → x + 1 < y) : s.card ≤ 6 := by
  apply span_succ 5 s a _ hg
  intro x hx
  exact ⟨(h x hx).1, by norm_num; linarith [(h x hx).2]⟩

theorem stream_bound {I J : Type} [DecidableEq J] (s : Finset I) (stream : I → J)
    (key : I → ℝ) (a : ℝ) (h : ∀ i ∈ s, a ≤ key i ∧ key i ≤ a + 6)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, stream i = stream j → i ≠ j →
      key i + 1 < key j ∨ key j + 1 < key i) :
    s.card ≤ 6 * (s.image stream).card := by
  refine Finset.card_le_mul_card_image s 6 fun b _ => ?_
  let t := s.filter (fun i => stream i = b)
  have sep (i : I) (hi : i ∈ t) (j : I) (hj : j ∈ t) (hne : i ≠ j) :
      key i + 1 < key j ∨ key j + 1 < key i := by
    obtain ⟨his, hib⟩ := Finset.mem_filter.mp hi
    obtain ⟨hjs, hjb⟩ := Finset.mem_filter.mp hj
    exact hsep i his j hjs (hib.trans hjb.symm) hne
  have hinj : Set.InjOn key ↑t := by
    intro i hi j hj he
    by_contra hne
    rcases sep i hi j hj hne with hlt | hlt <;> linarith
  rw [← Finset.card_image_iff.mpr hinj]
  apply six_in_span _ a
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    exact h i (Finset.mem_filter.mp hi).1
  · intro x hx y hy hxy
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
    exact (sep i hi j hj (fun he => hxy.ne (congrArg key he))).resolve_right (by linarith)

end Lumii.Localize
