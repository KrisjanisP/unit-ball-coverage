import Lumii.Localize.Core
import Lumii.ScoreBound.Sharp

/-!
Separated copies of the rational grid. A unit ball can meet just one
copy or an isolated site, so both the subset budget and the number of
distinct largest ranges scale linearly with the number of copies.
-/

open Lumii.ScoreBound

namespace Lumii.Localize
noncomputable section
open scoped Classical

variable {D m t r : ℕ}

private abbrev Index (D m t r : ℕ) := (Fin t × Label D m) ⊕ Fin r

private def slot : Index D m t r → ℕ
  | .inl (a,_) => a.val
  | .inr k => t + k.val

private def shift (D n : ℕ) : Point D := WithLp.toLp 2 fun _ => 10 * (n : ℝ)

private def sites : Index D m t r → Point D
  | .inl (a,i) => site i + shift D a.val
  | .inr k => shift D (t + k.val)

private def embed (a : Fin t) : Label D m ↪ Index D m t r :=
  ⟨fun i => .inl (a,i), by intro i j h; simpa using h⟩

private theorem site_bounds (hD : 0 < D) (hm : 0 < m) (i : Label D m) (j : Fin D) :
    -2 ≤ site i j ∧ site i j ≤ 2 := by
  have hr := radius_pos hD hm
  have hl := radius_large hD hm
  have hi : (i.2.1.val : ℝ) < m := Nat.cast_lt.mpr i.2.1.isLt
  have hn : (0 : ℝ) ≤ i.2.1.val := Nat.cast_nonneg _
  rw [site, PiLp.smul_apply, smul_eq_mul, le_inv_mul_iff₀ hr, inv_mul_le_iff₀ hr]
  have he : raw i j = if j = i.1 then mark D i.2.1 i.2.2 else 0 := rfl
  rw [he, mark]
  split_ifs <;> constructor <;> linarith

private theorem slot_bounds (hD : 0 < D) (hm : 0 < m) (i : Index D m t r) (j : Fin D) :
    10 * (slot i : ℝ) - 2 ≤ sites i j ∧ sites i j ≤ 10 * (slot i : ℝ) + 2 := by
  rcases i with ⟨a,i⟩ | k
  · rw [slot, sites, PiLp.add_apply]
    have hs : shift D a.val j = 10 * (a.val : ℝ) := rfl
    rw [hs]
    obtain ⟨hl,hu⟩ := site_bounds hD hm i j
    constructor <;> linarith
  · change 10 * ((t + k.val : ℕ) : ℝ) - 2 ≤ 10 * ((t + k.val : ℕ) : ℝ) ∧
      10 * ((t + k.val : ℕ) : ℝ) ≤ 10 * ((t + k.val : ℕ) : ℝ) + 2
    constructor <;> linarith

private theorem same_slot (hD : 0 < D) (hm : 0 < m) {i k : Index D m t r}
    (h : dist (sites i) (sites k) ≤ 2) : slot i = slot k := by
  let j : Fin D := ⟨0,hD⟩
  have hd := (PiLp.dist_apply_le (sites i) (sites k) j).trans h
  rw [Real.dist_eq, abs_le] at hd
  obtain ⟨hil,hiu⟩ := slot_bounds hD hm i j
  obtain ⟨hkl,hku⟩ := slot_bounds hD hm k j
  rcases lt_trichotomy (slot i) (slot k) with hlt | he | hgt
  · have : (slot i : ℝ) + 1 ≤ slot k := by exact_mod_cast Nat.succ_le_of_lt hlt
    linarith [hd.1]
  · exact he
  · have : (slot k : ℝ) + 1 ≤ slot i := by exact_mod_cast Nat.succ_le_of_lt hgt
    linarith [hd.2]

private theorem sites_injective (hD : 0 < D) (hm : 0 < m) :
    Function.Injective (sites (D:=D) (m:=m) (t:=t) (r:=r)) := by
  intro i j h
  have hs := same_slot hD hm (i:=i) (k:=j) (by rw [h,dist_self]; norm_num)
  rcases i with ⟨a,i⟩ | k <;> rcases j with ⟨b,j⟩ | l <;> simp only [slot] at hs
  · obtain rfl : a = b := Fin.ext hs
    have hij := (grid hD hm).2.1 (show site i = site j from add_right_cancel h)
    rw [hij]
  · omega
  · omega
  · rw [show k = l from Fin.ext (Nat.add_left_cancel hs)]

private theorem sites_rational (i : Index D m t r) (j : Fin D) :
    ∃ q : ℚ, sites i j = (q : ℝ) := by
  rcases i with ⟨a,i⟩ | k
  · obtain ⟨q,hq⟩ := site_rational i j
    refine ⟨q + 10 * (a.val : ℚ),?_⟩
    rw [sites,PiLp.add_apply,hq]
    push_cast
    rfl
  · refine ⟨10 * ((t + k.val : ℕ) : ℚ),?_⟩
    change 10 * ((t + k.val : ℕ) : ℝ) = _
    push_cast
    rfl

private theorem captured_slot (hD : 0 < D) (hm : 0 < m) {x : Point D} {i j : Index D m t r}
    (hi : i ∈ captured sites x) (hj : j ∈ captured sites x) : slot i = slot j := by
  apply same_slot hD hm
  exact (dist_triangle_left _ _ x).trans
    ((add_le_add ((mem_captured ..).mp hi) ((mem_captured ..).mp hj)).trans_eq one_add_one_eq_two)

private theorem mem_block (a : Fin t) (i : Label D m) (x : Point D) :
    embed (r:=r) a i ∈ captured sites x ↔ i ∈ captured site (x - shift D a.val) := by
  rw [mem_captured,mem_captured,dist_sub_eq_dist_add_left]
  rfl

private theorem block_trace (hD : 0 < D) (hm : 0 < m) {a : Fin t} {i : Label D m} {x : Point D}
    (hi : embed (r:=r) a i ∈ captured sites x) :
    captured (sites (m:=m) (t:=t) (r:=r)) x =
      (captured site (x - shift D a.val)).map (embed a) := by
  ext j
  rw [Finset.mem_map]
  constructor
  · intro hj
    have hs := captured_slot hD hm hi hj
    rcases j with ⟨b,j⟩ | k
    · change a.val = b.val at hs
      obtain rfl : a = b := Fin.ext hs
      exact ⟨j,(mem_block (r:=r) a j x).mp hj,rfl⟩
    · change a.val = t + k.val at hs
      omega
  · rintro ⟨j,hj,rfl⟩
    exact (mem_block a j x).mpr hj

private theorem trace_cases (hD : 0 < D) (hm : 0 < m) (x : Point D) :
    (captured (sites (m:=m) (t:=t) (r:=r)) x).card ≤ 1 ∨
      ∃ a : Fin t, captured (sites (m:=m) (t:=t) (r:=r)) x =
        (captured site (x - shift D a.val)).map (embed a) := by
  by_cases h : ∃ (a : Fin t) (i : Label D m), embed (r:=r) a i ∈ captured sites x
  · obtain ⟨a,i,hi⟩ := h
    exact .inr ⟨a,block_trace hD hm hi⟩
  left
  apply Finset.card_le_one.mpr
  rintro (⟨a,i⟩ | k) hi
  · exact (h ⟨a,i,hi⟩).elim
  rintro (⟨b,j⟩ | l) hj
  · exact (h ⟨b,j,hj⟩).elim
  have hs := captured_slot hD hm hi hj
  change t + k.val = t + l.val at hs
  rw [show k = l from Fin.ext (Nat.add_left_cancel hs)]

private theorem trace_bound (hD : 0 < D) (hm : 0 < m) (x : Point D) :
    (captured (sites (m:=m) (t:=t) (r:=r)) x).card ≤ D*(m+1) := by
  rcases trace_cases (t:=t) (r:=r) hD hm x with h | ⟨a,h⟩
  · exact h.trans (Nat.one_le_iff_ne_zero.mpr (by positivity))
  rw [h,Finset.card_map]
  exact largest hD hm _

private theorem blocks_count (hD : 2 ≤ D) (hm : 0 < m) :
    count (sites (D:=D) (m:=m) (t:=t) (r:=r)) ≤ t*(2*D*m)^D := by
  let sets (a : Fin t) : Finset (Finset (Index D m t r)) :=
    (Finset.univ.map (embed a)).powersetCard D
  have hsub : feasible sites Finset.univ ⊆ Finset.univ.biUnion sets := by
    intro s hs
    obtain ⟨hsD,x,hx⟩ := Finset.mem_filter.mp hs
    have hc := (Finset.mem_powersetCard.mp hsD).2
    have hcap : s ⊆ captured sites x := fun i hi => (mem_captured ..).mpr (hx i hi)
    rcases trace_cases (t:=t) (r:=r) (by omega : 0 < D) hm x with h | ⟨a,h⟩
    · have := (Finset.card_le_card hcap).trans h
      omega
    rw [h] at hcap
    exact Finset.mem_biUnion.mpr ⟨a,Finset.mem_univ _,Finset.mem_powersetCard.mpr
      ⟨hcap.trans (Finset.map_subset_map.mpr (Finset.subset_univ _)),hc⟩⟩
  refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
  simp only [sets,Finset.card_powersetCard,Finset.card_map,Finset.card_univ,label_card,
    Finset.sum_const,Fintype.card_fin,smul_eq_mul]
  exact Nat.mul_le_mul_left _ (Nat.choose_le_pow _ _)

private def blockPattern (u : Fin t × Choice D m) : Finset (Index D m t r) :=
  (pattern u.2).map (embed u.1)

private theorem pattern_nonempty (hD : 0 < D) (c : Choice D m) : (pattern c).Nonempty :=
  Finset.card_pos.mp (by rw [pattern_size]; positivity)

private theorem patterns_injective (hD : 0 < D) :
    Function.Injective (blockPattern (D:=D) (m:=m) (t:=t) (r:=r)) := by
  rintro ⟨a,c⟩ ⟨b,d⟩ h
  change (pattern c).map (embed (r:=r) a) = (pattern d).map (embed b) at h
  obtain ⟨i,hi⟩ := pattern_nonempty hD c
  have hj := (Finset.mem_map' (embed (r:=r) a)).mpr hi
  rw [h] at hj
  obtain ⟨j,_,he⟩ := Finset.mem_map.mp hj
  have hab : b = a := congrArg Prod.fst (Sum.inl.inj he)
  subst b
  rw [pattern_injective (Finset.map_inj.mp h)]

private theorem pattern_realized (hD : 0 < D) (hm : 0 < m) (u : Fin t × Choice D m) :
    ∃ x, captured sites x = blockPattern (r:=r) u := by
  obtain ⟨a,c⟩ := u
  obtain ⟨i,hi⟩ := pattern_nonempty hD c
  have hh : embed (r:=r) a i ∈ captured sites (centre c + shift D a.val) := by
    rw [mem_block,add_sub_cancel_right,at_centre hD hm]
    exact hi
  refine ⟨centre c + shift D a.val,?_⟩
  rw [block_trace hD hm hh,add_sub_cancel_right,at_centre hD hm]
  rfl

/-- Separated grids give additive lower bounds on fixed scores under both
a depth limit and a budget on coverable sets of `D` labels. -/
theorem blocks (D m t r : ℕ) (hD : 2 ≤ D) (hm : 0 < m) :
    ∃ (I : Type) (_ : Fintype I) (p : I → Point D),
      Fintype.card I = t * (2*D*m) + r ∧ Function.Injective p ∧
      (∀ i j, ∃ q : ℚ, p i j = (q:ℝ)) ∧ (∀ x, (captured p x).card ≤ 2*D*m) ∧
      count p ≤ t*(2*D*m)^D ∧
      ∀ F : Finset (Score I), (∀ f ∈ F, Preserves f) → Exact (captured p) F →
        t*m^D ≤ F.card := by
  have hd : 0 < D := by omega
  refine ⟨Index D m t r,inferInstance,sites,?_,sites_injective hd hm,sites_rational,?_,
    blocks_count hD hm,?_⟩
  · change Fintype.card ((Fin t × Label D m) ⊕ Fin r) = _
    rw [Fintype.card_sum,Fintype.card_prod,label_card,Fintype.card_fin,Fintype.card_fin]
  · intro x
    refine (trace_bound hd hm x).trans ?_
    calc
      D*(m+1) ≤ D*(2*m) := Nat.mul_le_mul_left _ (by omega)
      _ = 2*D*m := by ring
  · intro F hf he
    have h := count_forms (captured sites) blockPattern (D*(m+1)) (patterns_injective hd)
      (pattern_realized hd hm) (fun u => by rw [blockPattern,Finset.card_map,pattern_size])
      (trace_bound hd hm) F hf he
    simpa only [Fintype.card_prod,Fintype.card_fin,choice_card] using h

end
end Lumii.Localize
