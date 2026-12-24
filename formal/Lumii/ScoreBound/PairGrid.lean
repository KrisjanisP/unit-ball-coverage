import Lumii.ScoreBound.Interior

/-! Pair the interior indices on each axis as (1,2), (3,4), ...
Change the first coordinate in such a pair. The eligible coordinates
are unchanged by the operation, so the resulting map is an involution. -/

namespace Lumii.ScoreBound
open scoped Classical

private def mate {m : ℕ} (k : Fin m) : Fin m :=
  if h : 0 < k.val ∧ k.val + 1 < m then
    if k.val % 2 = 1 then
      if k.val + 2 < m then ⟨k.val + 1, h.2⟩ else k
    else
      ⟨k.val - 1, by omega⟩
  else
    k

private theorem mate_val {m : ℕ} (k : Fin m) :
    (mate k).val =
      if 0 < k.val ∧ k.val + 1 < m then
        if k.val % 2 = 1 then
          if k.val + 2 < m then k.val + 1 else k.val
        else
          k.val - 1
      else
        k.val := by
  unfold mate
  by_cases h1 : 0 < k.val ∧ k.val + 1 < m <;> simp [h1]
  by_cases h2 : k.val % 2 = 1 <;> simp [h2]
  by_cases h3 : k.val + 2 < m <;> simp [h3]

private theorem mate_involutive {m : ℕ} (k : Fin m) : mate (mate k) = k := by
  apply Fin.ext
  have h1 := mate_val (mate k)
  have h2 := mate_val k
  split_ifs at h2 <;> rw [h2] at h1 <;> split_ifs at h1 <;> omega

private theorem mate_interior {m : ℕ} {k : Fin m}
    (hk : 0 < k.val ∧ k.val + 1 < m) :
    0 < (mate k).val ∧ (mate k).val + 1 < m := by
  have h := mate_val k
  split_ifs at h <;> omega

private theorem mate_adj {m : ℕ} {k : Fin m} (hne : mate k ≠ k) :
    k.val + 1 = (mate k).val ∨ (mate k).val + 1 = k.val := by
  have hne' : (mate k).val ≠ k.val := fun heq => hne (Fin.ext heq)
  have h := mate_val k
  split_ifs at h <;> omega

private theorem mate_fixed_interior {m : ℕ} {k : Fin m}
    (hk : 0 < k.val ∧ k.val + 1 < m) (hfix : mate k = k) :
    k.val + 2 = m := by
  have heq : (mate k).val = k.val := congrArg Fin.val hfix
  have h := mate_val k
  split_ifs at h <;> omega

private noncomputable def active {D m : ℕ} (b : Choice D m) : Finset (Fin D) :=
  Finset.univ.filter fun j => mate (b j) ≠ b j

private def pick {D : ℕ} (J : Finset (Fin D)) : Option (Fin D) :=
  if h : J.Nonempty then some (J.min' h) else none

private theorem pick_mem {D : ℕ} {J : Finset (Fin D)} {j : Fin D}
    (h : pick J = some j) : j ∈ J := by
  unfold pick at h
  split_ifs at h with hne
  cases h
  exact J.min'_mem hne

private theorem pick_none_not_mem {D : ℕ} {J : Finset (Fin D)}
    (h : pick J = none) {j : Fin D} : j ∉ J := by
  unfold pick at h
  split_ifs at h with hne
  exact fun hj => hne ⟨j, hj⟩

private def flipAt {D m : ℕ} (b : Choice D m) (j : Fin D) : Choice D m :=
  fun i => if i = j then mate (b i) else b i

private theorem flipAt_involutive {D m : ℕ} (b : Choice D m) (j : Fin D) :
    flipAt (flipAt b j) j = b := by
  funext i
  by_cases h : i = j <;> simp [flipAt, h, mate_involutive]

private theorem flipAt_mem_interior {D m : ℕ} {b : Choice D m}
    (hb : b ∈ interior D m) (j : Fin D) :
    flipAt b j ∈ interior D m := by
  simp only [interior, Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
  intro i
  dsimp only [flipAt]
  split_ifs
  · exact mate_interior (hb i)
  · exact hb i

private theorem active_flipAt {D m : ℕ} (b : Choice D m) (j : Fin D) :
    active (flipAt b j) = active b := by
  ext i
  simp only [active, Finset.mem_filter, Finset.mem_univ, true_and]
  dsimp only [flipAt]
  split_ifs
  · rw [mate_involutive]
    exact ne_comm
  · rfl

private theorem adjacent_flipAt {D m : ℕ} {b : Choice D m} {j : Fin D}
    (hj : j ∈ active b) : adjacent b (flipAt b j) := by
  simp only [active, Finset.mem_filter, Finset.mem_univ, true_and] at hj
  refine ⟨j, fun k hk => ?_, ?_⟩
  · simp [flipAt, hk]
  · simpa [flipAt] using mate_adj hj

private theorem flipAt_ne {D m : ℕ} {b : Choice D m} {j : Fin D}
    (hj : j ∈ active b) : flipAt b j ≠ b := by
  simp only [active, Finset.mem_filter, Finset.mem_univ, true_and] at hj
  intro heq
  have h := congrFun heq j
  simp [flipAt] at h
  exact hj h

private noncomputable def pair {D m : ℕ} (b : Choice D m) : Choice D m :=
  if b ∈ interior D m then
    match pick (active b) with
    | some j => flipAt b j
    | none => b
  else
    b

private theorem pair_involutive {D m : ℕ} :
    Function.Involutive (pair (D := D) (m := m)) := by
  intro b
  by_cases hb : b ∈ interior D m
  · cases hpick : pick (active b) with
    | none =>
      have h1 : pair b = b := by simp [pair, hb, hpick]
      rw [h1, h1]
    | some j =>
      have h1 : pair b = flipAt b j := by simp [pair, hb, hpick]
      have hb' : pair b ∈ interior D m := by
        rw [h1]
        exact flipAt_mem_interior hb j
      have hpick' : pick (active (pair b)) = some j := by
        rw [h1, active_flipAt, hpick]
      have h2 : pair (pair b) = flipAt (pair b) j := by
        conv_lhs => rw [pair, ite_eq_left hb', hpick']
      rw [h2, h1, flipAt_involutive]
  · have h1 : pair b = b := by simp [pair, hb]
    rw [h1, h1]

private theorem pair_outside {D m : ℕ} {b : Choice D m}
    (hb : b ∉ interior D m) : pair b = b := by
  simp [pair, hb]

private theorem pair_adjacent {D m : ℕ} {b : Choice D m}
    (hne : pair b ≠ b) : adjacent b (pair b) := by
  by_cases hb : b ∈ interior D m
  · cases hpick : pick (active b) with
    | none =>
      exfalso
      exact hne (by simp [pair, hb, hpick])
    | some j =>
      have h1 : pair b = flipAt b j := by simp [pair, hb, hpick]
      rw [h1]
      exact adjacent_flipAt (pick_mem hpick)
  · exfalso
    exact hne (pair_outside hb)

private theorem pair_fixed_interior {D m : ℕ} {b : Choice D m}
    (hb : b ∈ interior D m) (hfix : pair b = b) (j : Fin D) :
    (b j).val + 2 = m := by
  have hbj : 0 < (b j).val ∧ (b j).val + 1 < m := by
    simp only [interior, Finset.mem_filter, Finset.mem_univ, true_and] at hb
    exact hb j
  have hnone : pick (active b) = none := by
    cases hpick : pick (active b) with
    | none => rfl
    | some i =>
      exfalso
      have h1 : pair b = flipAt b i := by simp [pair, hb, hpick]
      exact flipAt_ne (pick_mem hpick) (h1.symm.trans hfix)
  have hnotmem : j ∉ active b := pick_none_not_mem hnone
  have hmate : mate (b j) = b j := by
    by_contra hne
    exact hnotmem (by simp [active, hne])
  exact mate_fixed_interior hbj hmate

private theorem pair_fixed_card_le_one (D m : ℕ) :
    ((interior D m).filter fun b => pair b = b).card ≤ 1 := by
  set S := (interior D m).filter fun b => pair b = b
  rcases S.eq_empty_or_nonempty with h | ⟨b, hb⟩
  · simp [h]
  · have hsub : S ⊆ {b} := by
      intro c hc
      rw [Finset.mem_singleton]
      dsimp only [S] at hb hc
      simp only [Finset.mem_filter] at hb hc
      funext j
      apply Fin.ext
      have hbj := pair_fixed_interior hb.1 hb.2 j
      have hcj := pair_fixed_interior hc.1 hc.2 j
      omega
    exact (Finset.card_le_card hsub).trans (by simp)

theorem interior_pairing (D m : ℕ) :
    ∃ g : Choice D m → Choice D m,
      Function.Involutive g ∧
      (∀ b, b ∉ interior D m → g b = b) ∧
      (∀ b, g b ≠ b → adjacent b (g b)) ∧
      ((interior D m).filter fun b => g b = b).card ≤ 1 :=
  ⟨pair, pair_involutive, fun _ hb => pair_outside hb, fun _ hne => pair_adjacent hne,
    pair_fixed_card_le_one D m⟩

end Lumii.ScoreBound
