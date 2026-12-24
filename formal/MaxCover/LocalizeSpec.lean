import Lumii.Localize.ROM

/-! Symbolic output and tie regressions for the sparse unit-ball programs. -/

namespace MaxCover.LocalizeSpec

open Lumii Lumii.Driver Lumii.Localize
open Lumii.Driver.Addressed.Primitive hiding result
open Lumii.ScoreBound (Point)

/-- In every supported dimension the first strip pass has no windows.
The final zero offer therefore supplies the origin for both input formats. -/
theorem empty_unit (d : ℕ) :
    ∃ C : ℕ, 0 < C ∧ ∀ (p : Fin 0 → Point (d+2)) (w : Fin 0 → ℝ),
      let z := result d p w (List.finRange 0)
      z = (0,0) ∧ covered p z.1 = [] ∧
      Flat.Runs (weightedROM d) (start () (fun i => (p i,w i)))
        (finish (0 : Point (d+2)) 0 ([] : List (Fin 0))) (23 * C) C ∧
      Flat.Runs (unitROM d) (start () p)
        (finish (0 : Point (d+2)) 0 ([] : List (Fin 0))) (23 * C) C := by
  obtain ⟨C,hC,h⟩ := rom_runs d
  refine ⟨C,hC,fun p w => ?_⟩
  intro z
  obtain ⟨_,_,_,_,run⟩ := h 0 p
  obtain ⟨_,_,_,_,hw,hu⟩ := run w (fun i => Fin.elim0 i)
  obtain ⟨_,_,hr⟩ := hu (funext fun i => Fin.elim0 i)
  have hf : family p (List.finRange 0) = [] := by
    rw [family, List.finRange_succ, leaves]
    simp [strips, ordered, windows]
  have hz : result d p w (List.finRange 0) = (0,0) := by
    rw [result,hf]
    simp [sweep, PlaneCut.best]
  have hl : covered p z.1 = [] := by simp [covered]
  have ht : sorting 0 + count p = 1 := by simp [sorting, count, feasible]
  rw [hl,hz,ht,Nat.mul_one] at hw hr
  exact ⟨hz,hl,hw,hr⟩

/-- A zero-weight copy must be reported under its own label. -/
theorem coincident (d : ℕ) :
    ∃ C : ℕ, 0 < C ∧ ∀ (c : Point (d+2)) (a : ℝ), 0 < a →
      let p := fun _ : Fin 2 => c
      let w := ![a,0]
      let z := result d p w (List.finRange 2)
      z.2 = a ∧ covered p z.1 = [0,1] ∧
      Flat.Runs (weightedROM d) (start () (fun i => (p i,w i)))
        (finish z.1 a ([0,1] : List (Fin 2))) (23 * (C * (sorting 2 + count p))) (C * 3) := by
  obtain ⟨C,hC,h⟩ := rom_runs d
  refine ⟨C,hC,fun c a ha => ?_⟩
  intro p w z
  obtain ⟨_,_,_,_,run⟩ := h 2 p
  have hn : ∀ i, 0 ≤ w i := by
    intro i
    fin_cases i <;> simp [w,ha.le]
  obtain ⟨_,he,hm,_,hr,_⟩ := run w hn
  have hpos : a ≤ z.2 := by
    simpa [weight, Fin.sum_univ_two, p, w] using hm c
  have hs : z.2 = if dist z.1 c ≤ 1 then a else 0 := by
    simpa [weight, Fin.sum_univ_two, p, w] using he
  have hit : dist z.1 c ≤ 1 := by
    by_contra miss
    exact ha.not_ge (hpos.trans_eq (hs.trans (ite_eq_right miss)))
  rw [ite_eq_left hit] at hs
  have hl : covered p z.1 = [0,1] := by
    rw [covered, show List.finRange 2 = [0,1] by decide]
    simp [p,hit]
  rw [hl,hs] at hr
  exact ⟨hs,hl,hr⟩

private theorem midpoint {D : ℕ} (x v : Point D) (hv : ‖v‖ = 1)
    (hl : dist x (-v) ≤ 1) (hr : dist x v ≤ 1) : x = 0 := by
  rw [dist_eq_norm, sub_neg_eq_add] at hl
  rw [dist_eq_norm] at hr
  have hp := parallelogram_law_with_norm ℝ x v
  rw [hv] at hp
  have hs : ‖x‖ ^ 2 ≤ 0 := by
    linarith [(sq_le_sq₀ (norm_nonneg _) zero_le_one).mpr hl,
      (sq_le_sq₀ (norm_nonneg _) zero_le_one).mpr hr]
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hs (sq_nonneg _)))

/-- At tangency the origin attains both labels, and no other centre can. -/
theorem tangent_unit (d : ℕ) :
    ∃ C : ℕ, 0 < C ∧ ∀ v : Point (d+2), ‖v‖ = 1 →
      let p := ![-v,v]
      let z := result d p (fun _ => 1) (List.finRange 2)
      z = (0,2) ∧ covered p z.1 = [0,1] ∧
      Flat.Runs (weightedROM d) (start () (fun i => (p i,(1 : ℝ))))
        (finish (0 : Point (d+2)) 2 ([0,1] : List (Fin 2)))
        (23 * (C * (sorting 2 + count p))) (C * 3) ∧
      Flat.Runs (unitROM d) (start () p)
        (finish (0 : Point (d+2)) 2 ([0,1] : List (Fin 2)))
        (23 * (C * (sorting 2 + count p))) (C * 3) := by
  obtain ⟨C,hC,h⟩ := rom_runs d
  refine ⟨C,hC,fun v hv => ?_⟩
  intro p z
  obtain ⟨_,_,_,_,run⟩ := h 2 p
  obtain ⟨_,_,_,_,hw,hu⟩ := run (fun _ => 1) (fun _ => zero_le_one)
  obtain ⟨he,hm,hr⟩ := hu rfl
  have h0 : covered p 0 = List.finRange 2 := by
    rw [covered, show List.finRange 2 = [0,1] by decide]
    simp [p,hv]
  have hl : covered p z.1 = List.finRange 2 := by
    apply List.Sublist.eq_of_length_le List.filter_sublist
    have hlen := hm 0
    rw [h0,he] at hlen
    exact Nat.cast_le.mp hlen
  have hit (i : Fin 2) : dist z.1 (p i) ≤ 1 :=
    (mem_covered ..).mp (hl.symm ▸ List.mem_finRange i)
  have hx : z.1 = 0 := midpoint z.1 v hv (hit 0) (hit 1)
  have hs : z.2 = 2 := by rw [he,hl,List.length_finRange]; norm_num
  rw [show List.finRange 2 = [0,1] by decide] at hl
  rw [hl,hx,hs] at hw hr
  exact ⟨Prod.ext hx hs,hl,hw,hr⟩

/-- All-zero weights select the first offer in the order fixed by geometry,
not just some maximizer. The same list of linear forms works for every weight. -/
theorem zero_weights_first (d : ℕ) :
    ∃ C : ℕ, 0 < C ∧ ∀ (n : ℕ) (p : Fin n → Point (d+2)),
      let Q := script d p (List.finRange n)
      let z := result d p 0 (List.finRange n)
      Q.run 0 0 (0,-1) = z ∧ z.2 = 0 ∧
      (∃ (g : (Fin n → ℝ) →ₗ[ℝ] ℝ) (u : List (Point (d+2) × ((Fin n → ℝ) →ₗ[ℝ] ℝ))),
        ∀ w, ScoreBound.offers Q w 0 = (z.1,g w) :: u.map (fun q => (q.1,q.2 w))) ∧
      Flat.Runs (weightedROM d) (start () (fun i => (p i,(0 : ℝ))))
        (finish z.1 0 (covered p z.1)) (23 * (C * (sorting n + count p))) (C * (n+1)) := by
  obtain ⟨C,hC,h⟩ := rom_runs d
  refine ⟨C,hC,fun n p => ?_⟩
  intro Q z
  obtain ⟨L,_,_,hL,run⟩ := h n p
  obtain ⟨hQ,_,_,⟨l,u,x,g,hsplit,hz,hlt,_⟩,hr,_⟩ := run 0 (fun _ => le_rfl)
  rw [map_zero] at hz
  have hs : z.2 = 0 := congrArg Prod.snd hz
  have hempty : l = [] := by
    cases l with
    | nil => rfl
    | cons q l =>
      have hbad := hlt q List.mem_cons_self
      rw [map_zero,hs] at hbad
      exact (lt_irrefl _ hbad).elim
  rw [hs] at hr
  refine ⟨hQ,hs,⟨g,u,fun w => ?_⟩,hr⟩
  rw [hL w,hsplit,hempty,List.nil_append,List.map_cons,show z.1 = x from congrArg Prod.fst hz]

private theorem single_site_probe {I : Type} (p : I → Point 2) (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (L : List I) (c : Point 2) (hc : ∀ i ∈ L, p i = c)
    (hs : ∑ i : Fin L.length, w (L.get i) = 1) :
    let a := Localize.probe 0 p w L
    a.2 = 1 ∧ dist a.1 c ≤ 1 := by
  intro a
  have hp (i : Fin L.length) : p (L.get i) = c := hc _ (L.get_mem i)
  have val (x : Point 2) : Reduction.balls (p ∘ L.get) (fun _ => 1) (fun _ => true)
      (w ∘ L.get) x = if dist x c ≤ 1 then 1 else 0 := by
    simp only [Reduction.balls, Reduction.ballHit, Function.comp_apply, hp, ite_true]
    by_cases hit : dist x c ≤ 1
    · simp only [ite_eq_left hit, hs]
    · simp only [ite_eq_right hit, Finset.sum_const_zero]
  obtain ⟨he,hm⟩ := answer_spec 0 (p ∘ L.get) (fun _ => 1) (fun _ => true)
    (w ∘ L.get) (fun _ => zero_le_one) (fun i => hw (L.get i))
  have hpos := hm c
  rw [val, dist_self, ite_eq_left zero_le_one] at hpos
  have hscore : a.2 = if dist a.1 c ≤ 1 then 1 else 0 := he.trans (val _)
  split at hscore
  · exact ⟨hscore,by assumption⟩
  · exact (zero_lt_one.not_ge (hpos.trans_eq hscore)).elim

/-- Two disjoint leaves tie at one. The first wins and the output retains
its zero-weight label before its positive label in original input order. -/
theorem split_tie :
    ∃ C : ℕ, 0 < C ∧
      let v : Point 2 := WithLp.toLp 2 ![5,0]
      let p : Fin 3 → Point 2 := ![0,v,0]
      let w : Fin 3 → ℝ := ![0,1,1]
      let z := result 0 p w (List.finRange 3)
      family p (List.finRange 3) = [[0,2],[1]] ∧
      z = Localize.probe 0 p w [0,2] ∧ z.2 = 1 ∧ (Localize.probe 0 p w [1]).2 = 1 ∧
      covered p z.1 = [0,2] ∧
      Flat.Runs (weightedROM 0) (start () (fun i => (p i,w i)))
        (finish z.1 1 ([0,2] : List (Fin 3))) (23 * (C * (sorting 3 + count p))) (C * 4) := by
  obtain ⟨C,hC,h⟩ := rom_runs 0
  refine ⟨C,hC,?_⟩
  intro v p w z
  have hf : family p (List.finRange 3) = [[0,2],[1]] := by
    rw [family,show List.finRange 2 = [0,1] by decide,show List.finRange 3 = [0,1,2] by decide]
    norm_num [p, v, leaves, strips, ordered, List.mergeSort.eq_3, List.MergeSort.Internal.splitInTwo,
      List.merge.eq_3, windows, front, rest, List.takeWhile_cons, List.dropWhile_cons]
  have hw : ∀ i, 0 ≤ w i := by
    intro i
    fin_cases i <;> simp [w]
  obtain ⟨ha,hit⟩ := single_site_probe p w hw [0,2] 0 (by simp [p])
    ((Fin.sum_univ_two (fun i => w ([0,2].get i))).trans (zero_add (1 : ℝ)))
  obtain ⟨hb,_⟩ := single_site_probe p w hw [1] v (by simp [p])
    (Fin.sum_univ_one (fun i => w ([1].get i)))
  have hz : z = Localize.probe 0 p w [0,2] := by
    unfold z
    rw [result,hf]
    norm_num [sweep, PlaneCut.best, ha, hb]
  have hs : z.2 = 1 := (congrArg Prod.snd hz).trans ha
  have hl : covered p z.1 = [0,2] := by
    rw [hz,covered,show List.finRange 3 = [0,1,2] by decide]
    let x := (Localize.probe 0 p w [0,2]).1
    have hdist : 5 ≤ dist (0 : Point 2) v := by
      have hcoord := PiLp.dist_apply_le (0 : Point 2) v 0
      change dist (0 : ℝ) 5 ≤ dist (0 : Point 2) v at hcoord
      simpa [Real.dist_eq] using hcoord
    have miss : ¬dist x v ≤ 1 := by
      have ht := dist_triangle (0 : Point 2) x v
      rw [dist_comm 0 x] at ht
      change dist x 0 ≤ 1 at hit
      linarith
    rw [dist_zero_right] at hit
    simp [p,hit,miss,x]
  obtain ⟨_,_,_,_,run⟩ := h 3 p
  obtain ⟨_,_,_,_,hr,_⟩ := run w hw
  rw [hl,hs] at hr
  exact ⟨hf,hz,hs,hb,hl,hr⟩

end MaxCover.LocalizeSpec
