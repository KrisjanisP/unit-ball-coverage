import Lumii.Localize.Stream
import Lumii.Localize.StreamCost
import Lumii.Localize.Diagonal
import Lumii.Localize.Queue
import Lumii.Localize.Tournament

/-! Symbolic regressions for the implicit matching specification. -/

namespace MaxCover.ImplicitSpec

open Lumii.SphereChart Lumii.Driver.Consensus Lumii.Localize Lumii.Localize.Implicit
open scoped Classical

noncomputable section

theorem empty (p q B : Fin 0 → Space) :
    roots 0 = ∅ ∧ batches p B = [] ∧ winner p q B = (0,0) ∧
      loads p B [] (List.finRange 3) (roots 0) = 0 ∧
      width p B [] (List.finRange 3) (roots 0) = 0 := by
  have hr : roots 0 = ∅ := Finset.card_eq_zero.mp (roots_card 0)
  have ha : List.finRange 3 = [0,1,2] := by decide
  have hb : batches p B = [] := by
    rw [batches, hr, ha, scan]
    simp [roll, next, strips, ordered, windows]
  refine ⟨hr, hb, ?_, ?_, ?_⟩
  · rw [winner, hb]
    norm_num [solve, sweep, Lumii.PlaneCut.best]
  · rw [hr, ha, loads]
    simp [roll, next, strips, ordered, windows]
  · rw [hr, ha, width]
    simp [roll, next, strips, ordered, windows]

private def zAxis (z : ℝ) : Space := WithLp.toLp 2 ![0,0,z]

private theorem zAxis_dist (a b : ℝ) : dist (zAxis a) (zAxis b) = |a - b| := by
  rw [PiLp.dist_eq_of_L2]
  simp [zAxis, Fin.sum_univ_three, Real.dist_eq, Real.sqrt_sq_eq_abs]

private theorem zAxis_zero : zAxis 0 = 0 := by
  apply PiLp.ext
  intro j
  fin_cases j <;> simp [zAxis]

private theorem zAxis_sub (a b : ℝ) : zAxis a - zAxis b = zAxis (a-b) := by
  apply PiLp.ext
  intro j
  fin_cases j <;> simp [zAxis]

private theorem zAxis_add (a b : ℝ) : zAxis a + zAxis b = zAxis (a+b) := by
  apply PiLp.ext
  intro j
  fin_cases j <;> simp [zAxis]

private theorem zAxis_norm (a : ℝ) : ‖zAxis a‖ = |a| := by
  calc
    _ = dist (zAxis a) (zAxis 0) := by rw [zAxis_zero, dist_zero_right]
    _ = |a| := by rw [zAxis_dist, sub_zero]

private def pairSites (z : ℝ) : Fin 2 → Space := ![zAxis 0, zAxis z]

private theorem pairSites_sep {z : ℝ} (hz : 2 < z) : Separated (pairSites z) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> try contradiction
  · simpa [pairSites, zAxis_dist, abs_neg, abs_of_pos (lt_trans (by norm_num) hz)] using hz
  · simpa [pairSites, zAxis_dist, abs_of_pos (lt_trans (by norm_num) hz)] using hz

private def sites := pairSites 6

private theorem sites_sep : Separated sites := pairSites_sep (by norm_num)

private theorem separated_injective {n : ℕ} {p : Fin n → Space} (hs : Separated p) :
    Function.Injective p := by
  intro i j h
  by_contra hn
  have := hs i j hn
  rw [h, dist_self] at this
  norm_num at this

private theorem sites_flat (i : Fin 2) : sites i 0 = 0 ∧ sites i 1 = 0 := by
  fin_cases i <;> simp [sites, pairSites, zAxis]

private def row (i : Fin 2) (xs : List ℝ) : Record 2 := (i,xs)

private def level (xs : List ℝ) : Finset (Record 2) :=
  Finset.univ.image (fun i => row i xs)

private theorem level_card (xs : List ℝ) : (level xs).card = 2 := by
  rw [level, Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)]
  simp

private theorem child_flat {K : Axes} {j : Fin 3} {xs : List ℝ}
    (hK : ∀ i k : Fin 2, stem sites K (i,k) = row i xs)
    (hj : ∀ k : Fin 2, sites k j = 0) (i : Fin 2) :
    children sites K j (row i xs) = {row i (0 :: xs)} := by
  have hs (a b : Fin 2) : stem sites (j :: K) (a,b) = row a (0 :: xs) := by
    have h := congrArg Prod.snd (hK a b)
    change K.map (fun k => sites b k) = xs at h
    simp [stem, row, hj, h]
  ext u
  rw [mem_children, Finset.mem_singleton]
  constructor
  · rintro ⟨hu,⟨⟨a,b⟩,rfl⟩⟩
    rw [hs] at hu ⊢
    have he := congrArg Prod.fst hu
    cases he
    rfl
  · rintro rfl
    exact ⟨rfl, (i,i), hs i i⟩

private theorem first_child (i : Fin 2) :
    children sites [] 0 (row i []) = {row i [0]} :=
  child_flat (fun _ _ => rfl) (fun k => (sites_flat k).1) i

private theorem second_child (i : Fin 2) :
    children sites [0] 1 (row i [0]) = {row i [0,0]} :=
  child_flat (fun i k => by simp [stem, row, (sites_flat k).1])
    (fun k => (sites_flat k).2) i

private theorem next_level {K : Axes} {j : Fin 3} {xs ys : List ℝ}
    (h : ∀ i, children sites K j (row i xs) = {row i ys}) :
    next sites K j (level xs) = level ys := by
  ext u
  simp [next, level, h, eq_comm]

private theorem roll_level {K : Axes} {j : Fin 3} {xs ys : List ℝ}
    (h : next sites K j (level xs) = level (0 :: ys))
    (hj : ∀ i, sites i j = 0) :
    roll sites sites K j (level xs) = [level (0 :: ys)] := by
  let M := [row 0 (0 :: ys), row 1 (0 :: ys)]
  have he : M.toFinset = level (0 :: ys) := by
    ext u
    simp [M, level, Fin.exists_fin_two, eq_comm]
  have hk (i : Fin 2) : key sites j (row i (0 :: ys)) = 0 := by
    simp [key, value, row, hj]
  have hs : M.Pairwise (fun a b => key sites j a ≤ key sites j b) := by
    simp [M, hk]
  rw [roll_merge sites sites K j _ M hs (he.trans h.symm)]
  norm_num [M, windows, front, rest, List.takeWhile_cons, List.dropWhile_cons, hk, ← he]

/-- Two targets share the first two prefix levels. Each of those actual
windows contains just one record per source, not one per pair. -/
theorem compressed_prefix :
    Separated sites ∧ (∀ i, sites i 0 = 0 ∧ sites i 1 = 0) ∧
      sites 0 2 = 0 ∧ sites 1 2 = 6 ∧
      roll sites sites [] 0 (roots 2) = [level [0]] ∧
      roll sites sites [0] 1 (level [0]) = [level [0,0]] ∧
      (level [0]).card = 2 ∧ (level [0,0]).card = 2 ∧
      (next sites [1,0] 2 (level [0,0])).card = 4 := by
  refine ⟨sites_sep, sites_flat, by simp [sites, pairSites, zAxis], by simp [sites, pairSites, zAxis],
    roll_level (next_level first_child) (fun i => (sites_flat i).1),
    roll_level (next_level second_child) (fun i => (sites_flat i).2),
    level_card _, level_card _, ?_⟩
  let L : List (Edge 2) := Finset.univ.toList
  have hf : Full sites [1,0] L := by simp [Full, L]
  have ha : active sites [1,0] L = level [0,0] := by
    ext u
    simp [active, L, level, stem, row, (sites_flat _).1, (sites_flat _).2]
  rw [← ha, next_active sites [1,0] 2 L hf, active, List.toFinset_card_of_nodup]
  · simp [L]
  · apply (Finset.nodup_toList _).map
    exact stem_injective sites (separated_injective sites_sep) [2,1,0]
      (by intro j; fin_cases j <;> decide)

/-- Set projection and sorting do not certify uniqueness, hence cannot
justify a stream-length charge by the number of children. -/
theorem repeated_child :
    let c := row 0 [0]
    let v := key sites 0
    let A := next sites [] 0 ({row 0 []} : Finset (Record 2))
    ([c,c] : List (Record 2)).Pairwise (fun a b => v a ≤ v b) ∧
      ([c,c] : List (Record 2)).toFinset = A ∧
      ([c,c] : List (Record 2)).length = 2 ∧ A.toList = [c] ∧ A.card = 1 := by
  simp [next, first_child]

private def diag : Finset (Edge 2) := {(0,0),(1,1)}

private theorem batch_hit {n : ℕ} (p q : Fin n → Space) (hq : Separated q)
    (t : Space) (hne : (contacts p q t).Nonempty) :
    ∃ X ∈ batches p q, ∀ e ∈ contacts p q t, e ∈ X := by
  let L : List (Edge n) := Finset.univ.toList
  have ha (e : Edge n) : e ∈ L := by simp [L]
  obtain ⟨Y, hY, hc⟩ := keys_cover p q q
    (fun _ _ => ⟨le_rfl, le_add_of_nonneg_right zero_le_one⟩) L ha t hne
  have hp := batches_perm p q (separated_injective hq) L (Finset.nodup_toList _) ha
  obtain ⟨X,hX,hXY⟩ := (perm_properties hp).2.2 Y hY
  exact ⟨X,hX,fun e he => hXY.mem_iff.mpr (hc e he)⟩

/-- Two equal displacements remain separate edge labels, both at the identity
translation and in a common batch. -/
theorem identity_labels :
    shifts sites sites (0,0) = 0 ∧ shifts sites sites (1,1) = 0 ∧
      contacts sites sites 0 = diag ∧
      ∃ X ∈ batches sites sites, (0,0) ∈ X ∧ (1,1) ∈ X := by
  have he : contacts sites sites 0 = diag := by
    ext e
    obtain ⟨i,j⟩ := e
    fin_cases i <;> fin_cases j <;>
      norm_num [contacts, shifts, sites, pairSites, zAxis_sub, ← zAxis_zero, zAxis_dist, diag]
  obtain ⟨X,hX,h⟩ := batch_hit sites sites sites_sep 0 (by rw [he]; simp [diag])
  rw [he] at h
  exact ⟨sub_self _, sub_self _, he, X, hX, h _ (by simp [diag]), h _ (by simp [diag])⟩

/-- Two distinct displacement votes at distance two are both accepted at
their midpoint, exactly at the closed unit cutoff. -/
theorem closed_boundary :
    let q := pairSites 8
    let t := zAxis 1
    dist t (shifts sites q (0,0)) = 1 ∧ dist t (shifts sites q (1,1)) = 1 ∧
      contacts sites q t = diag ∧
      ∃ X ∈ batches sites q, (0,0) ∈ X ∧ (1,1) ∈ X := by
  intro q t
  have he : contacts sites q t = diag := by
    ext e
    obtain ⟨i,j⟩ := e
    fin_cases i <;> fin_cases j <;>
      norm_num [q, t, contacts, shifts, sites, pairSites, zAxis_sub, zAxis_add, zAxis_dist,
        zAxis_norm, diag]
  obtain ⟨X,hX,h⟩ := batch_hit sites q (pairSites_sep (by norm_num)) t
    (by rw [he]; simp [diag])
  rw [he] at h
  refine ⟨?_, ?_, he, X, hX, h _ (by simp [diag]), h _ (by simp [diag])⟩ <;>
    norm_num [q, t, shifts, sites, pairSites, zAxis_sub, zAxis_dist, zAxis_norm]

private def votes : Fin 3 → Space := ![0,0,zAxis 1]

/-- The two orderings are distinct nonidentity permutations. Two votes
coincide, but their labels still contribute to the sole feasible triple. -/
theorem independent_permutations :
    let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
    let τ : Equiv.Perm (Fin 3) := Equiv.swap 1 2
    σ ≠ τ ∧ σ ≠ Equiv.refl _ ∧ τ ≠ Equiv.refl _ ∧ votes 0 = votes 1 ∧
      count (shifts (source votes ∘ σ) (target votes ∘ τ)) =
        count (shifts (source votes) (target votes)) ∧
      count (shifts (source votes) (target votes)) = 1 := by
  intro σ τ
  have hv : count votes = 1 := by
    unfold count feasible
    have hcard : (Finset.univ : Finset (Fin 3)).card = 3 := by simp
    have hps := Finset.powersetCard_self (Finset.univ : Finset (Fin 3))
    rw [hcard] at hps
    rw [hps]
    have h : ∃ x : Space, ∀ i ∈ (Finset.univ : Finset (Fin 3)), dist x (votes i) ≤ 1 := by
      refine ⟨0,fun i _ => ?_⟩
      fin_cases i <;> norm_num [votes, zAxis_norm]
    rw [Finset.filter_singleton, ite_eq_left h, Finset.card_singleton]
  refine ⟨?_, ?_, ?_, rfl, (diagonal_reorder votes σ τ).trans (diagonal_count votes).symm,
    (diagonal_count votes).trans hv⟩
  · intro h
    have he := DFunLike.congr_fun h (0 : Fin 3)
    simp [σ, τ, Equiv.swap_apply_def] at he
  · intro h
    have he := DFunLike.congr_fun h (0 : Fin 3)
    simp [σ] at he
  · intro h
    have he := DFunLike.congr_fun h (1 : Fin 3)
    simp [τ] at he

private def scaled (x : ℝ) : ℝ := (2 / 3) * x

private theorem sorted_scaled (x : ℝ) (hx : 0 ≤ x) :
    ([0,x] : List ℝ).Pairwise (fun a b => scaled a ≤ scaled b) := by
  simp [scaled, hx]

private theorem queue_done : queueScan scaled [] [] = [] := by
  rw [queueScan.eq_def, List.nil_append]

/-- At the outer equality the second record is read into the first window
and then emitted again from carry after the input is exhausted. -/
theorem queue_outer_eof :
    ([0,6] : List ℝ).map scaled = [0,4] ∧
      queueScan scaled [] [0,6] = [([0,6],[0,6]), ([],[6])] ∧
      (queueScan scaled [] [0,6]).map Prod.snd = windows scaled [0,6] ∧
      (queueScan scaled [] [0,6]).flatMap Prod.fst = [0,6] := by
  have he : queueScan scaled [6] [] = [([], [6])] := by
    rw [queueScan.eq_def, List.append_nil]
    norm_num [scaled, List.dropWhile_cons, queue_done]
  refine ⟨by norm_num [scaled], ?_, ?_⟩
  · rw [queueScan.eq_def, List.nil_append]
    norm_num [scaled, List.takeWhile_cons, List.dropWhile_cons, he]
  · have h := queue_consumption scaled [] [0,6] (sorted_scaled 6 (by norm_num)) (by simp)
    exact ⟨h.1,h.2.1⟩

/-- At the inner equality the second record is read, then dropped rather
than carried into a second window. -/
theorem queue_inner_eof :
    ([0,3] : List ℝ).map scaled = [0,2] ∧
      queueScan scaled [] [0,3] = [([0,3],[0,3])] ∧
      (queueScan scaled [] [0,3]).map Prod.snd = windows scaled [0,3] ∧
      (queueScan scaled [] [0,3]).flatMap Prod.fst = [0,3] := by
  refine ⟨by norm_num [scaled], ?_, ?_⟩
  · rw [queueScan.eq_def, List.nil_append]
    norm_num [scaled, List.takeWhile_cons, List.dropWhile_cons, queue_done]
  · have h := queue_consumption scaled [] [0,3] (sorted_scaled 3 (by norm_num)) (by simp)
    exact ⟨h.1,h.2.1⟩

open Lumii.Localize.Tournament

/-- Two sorted runs have distinct labels at the same minimum key. Popping
either minimum must retain the other, and the left tie is popped first. -/
theorem tournament_ties :
    let v : ℝ × ℕ → ℝ := Prod.fst
    let L : List (ℝ × ℕ) := [(0,10),(1,11)]
    let R : List (ℝ × ℕ) := [(0,20),(2,21)]
    let t := pair v (.leaf L) (.leaf R)
    let M := [(0,10),(0,20),(1,11),(2,21)]
    L.Pairwise (fun a b => v a ≤ v b) ∧ R.Pairwise (fun a b => v a ≤ v b) ∧
      M.Pairwise (fun a b => v a ≤ v b) ∧
      ∃ k, Reads v t M k ∧ k ≤ 8 := by
  intro v L R t M
  have hV : Valid v t := pair_valid v trivial trivial
  obtain ⟨k,hk,hb⟩ := drains v t hV
  have hm : menu v t = M := by
    norm_num [t, v, L, R, M, pair, menu, List.merge.eq_3]
  rw [hm] at hk hb
  refine ⟨?_, ?_, ?_, k, hk, ?_⟩
  · norm_num [L, v, List.pairwise_cons]
  · norm_num [R, v, List.pairwise_cons]
  · norm_num [M, v, List.pairwise_cons]
  · simpa [t, pair, height, M] using hb

end
end MaxCover.ImplicitSpec
