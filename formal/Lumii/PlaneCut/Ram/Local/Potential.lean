import Lumii.PlaneCut.Ram.Local.Geo
import Lumii.PlaneCut.Ram.Local.Series
import Lumii.PlaneCut.Ram.Local.Compare
import Lumii.PlaneCut.Reduce.SelectCost

/-! The finite row and pair scans give numerical potentials on a path. -/

namespace Lumii.PlaneCut.Ram.Local
noncomputable section
open Generator Filter Reduce
open scoped Classical

variable {E : Env} {p : Path E}

private theorem poolSum {L : E.Dom → List Key} (hL : Series p (Site p) L)
    (f : E.Dom → Key → ℝ)
    (hf : ∀ a, Site p a → Number p (fun x => f x (a x))) :
    Number p (fun x => ∑ k ∈ (L x).toFinset, f x k) := by
  refine (((hL.dedup (Site.same p)).map f hf).sum).congr
    (Eventually.of_forall fun x => ?_)
  rw [← List.sum_toFinset (f x) (List.nodup_dedup (L x)), List.toFinset_dedup]

private theorem poolFilterSum {L : E.Dom → List Key} (hL : Series p (Site p) L)
    (q : E.Dom → Key → Prop) [∀ x k, Decidable (q x k)]
    (hq : ∀ a, Site p a → Settled p (fun x => q x (a x)))
    (f : E.Dom → Key → ℝ)
    (hf : ∀ a, Site p a → Number p (fun x => f x (a x))) :
    Number p (fun x => ∑ k ∈ (L x).toFinset.filter (q x), f x k) := by
  refine (poolSum hL (fun x k => if q x k then f x k else 0)
    (fun a ha => Number.ite (hq a ha) (hf a ha) (Number.zero p))).congr
    (Eventually.of_forall fun x => (Finset.sum_filter (q x) (f x)).symm)

private theorem localWeight {L : E.Dom → List Key} (hL : Series p (Site p) L)
    {a} (ha : Site p a) :
    Number p (fun x => weight (L x) (a x)) := by
  unfold weight
  have hc := @Series.count E p Key (Site p) L (Classical.decEq Key) hL (Site.same p) a ha
  exact hc.cast.div hL.length.cast

private theorem settledAll {A : E.Dom → List Key} (hA : Series p (Site p) A)
    (q : E.Dom → Key → Prop) (hq : ∀ a, Site p a → Settled p (fun x => q x (a x))) :
    Settled p (fun x => ∀ k ∈ A x, q x k) := by
  obtain ⟨fs, hf, he⟩ := hA
  refine Settled.congr (a := fun x => ∀ k ∈ fs.map (fun a => a x), q x k) ?_
    (he.mono fun x hx => by rw [hx])
  clear he
  induction fs with
  | nil => exact Or.inl (Eventually.of_forall fun _ => by simp)
  | cons a fs ih =>
    rw [List.forall_mem_cons] at hf
    exact ((hq a hf.1).and (ih hf.2)).congr
      (Eventually.of_forall fun _ => by simp only [List.map_cons, List.forall_mem_cons])

private theorem pairsFrozen {A : E.Dom → List Key} (hA : Series p (Site p) A)
    (r : E.Dom → Key → Key → Prop)
    (hr : ∀ a b, Site p a → Site p b → Settled p (fun x => r x (a x) (b x))) :
    Frozen p (fun x => Sample.pairsIn (r x) (A x)) := by
  obtain ⟨fs, hf, he⟩ := hA
  refine Frozen.congr (u := fun x => Sample.pairsIn (r x) (fs.map (fun a => a x))) ?_
    (he.mono fun x hx => by rw [hx])
  clear he
  induction fs with
  | nil => exact Frozen.const p 0
  | cons a fs ih =>
    rw [List.forall_mem_cons] at hf
    have ht : Series p (Site p) (fun x => fs.map (fun b => b x)) :=
      ⟨fs, hf.2, Eventually.of_forall fun _ => rfl⟩
    obtain ⟨v, hv⟩ := (ht.filter (fun x k => decide (r x (a x) k))
      (fun b hb => (hr a b hf.1 hb).decide)).length
    obtain ⟨w, hw⟩ := ih hf.2
    refine ⟨v + w, ?_⟩
    filter_upwards [hv, hw] with x hx hy
    simp only [List.map_cons, Sample.pairsIn, hx, hy]

private theorem localMass {L : E.Dom → List Key} (hL : Series p (Site p) L)
    (r : E.Dom → Key → Key → Prop)
    (hr : ∀ a b, Site p a → Site p b → Settled p (fun x => r x (a x) (b x)))
    {a} (ha : Site p a) :
    Number p (fun x => Sample.mass (L x).toFinset (weight (L x)) {k | r x (a x) k}) := by
  unfold Sample.mass
  exact poolFilterSum hL (fun x k => k ∈ {b | r x (a x) b})
    (fun b hb => hr a b ha hb) (fun x => weight (L x)) (fun _ => localWeight hL)

private theorem localRate {L : E.Dom → List Key} (hL : Series p (Site p) L)
    (r : E.Dom → Key → Key → Prop)
    (hr : ∀ a b, Site p a → Site p b → Settled p (fun x => r x (a x) (b x))) :
    Number p (fun x => Sample.rate (L x).toFinset (weight (L x)) (r x)) := by
  unfold Sample.rate
  exact (poolSum hL
    (fun x k => weight (L x) k * Sample.mass (L x).toFinset (weight (L x)) {b | r x k b})
    (fun _ ha => (localWeight hL ha).mul (localMass hL r hr ha))).div (Number.two p)

private theorem localPairMean {L A : E.Dom → List Key} (hL : Series p (Site p) L)
    (hA : Series p (Site p) A) (r : E.Dom → Key → Key → Prop)
    (hr : ∀ a b, Site p a → Site p b → Settled p (fun x => r x (a x) (b x))) (n : ℕ) :
    Number p (fun x => Sample.pairMean (L x).toFinset (weight (L x)) (r x) n (A x)
      (Sample.pairsIn (r x) (A x))) := by
  unfold Sample.pairMean
  have hsum := (hA.map
    (fun x k => Sample.mass (L x).toFinset (weight (L x)) {b | r x k b})
    (fun _ ha => localMass hL r hr ha)).sum
  have hn := Number.nat p n
  exact ((pairsFrozen hA r hr).cast.add (hn.mul hsum)).add
    ((hn.mul (hn.sub (Number.one p))).mul (localRate hL r hr))

private theorem localScale (t : ℕ) {d : E.Dom → ℝ} (hd : Number p d) :
    Number p (fun x => Sample.scale t (d x)) := by
  unfold Sample.scale
  exact Number.ite (hd.eq (Number.zero p)) (Number.one p)
    (((Number.nat p 4).mul ((Number.nat p t).pow 2)).mul hd)

private theorem localPickerDiv {a b : E.Dom → ℝ} (ha : Number p a) (hb : Number p b) :
    Number p (fun x => Table.pickerDiv (a x) (b x)) := by
  unfold Table.pickerDiv
  exact Number.ite (hb.eq (Number.zero p)) (Number.zero p) (ha.div hb)

private theorem localRowMiss {L A B : E.Dom → List Key} (hL : Series p (Site p) L)
    (hA : Series p (Site p) A) (hB : Series p (Site p) B) (ρ n : ℕ) :
    Number p (fun x => Table.rowMiss (L x).toFinset (weight (L x)) ρ n (A x) (B x)) := by
  have hm : Number p (fun x => Table.rowMass (L x).toFinset (weight (L x)) (B x)) := by
    unfold Table.rowMass
    exact poolFilterSum hL (fun x k => (B x).contains k = true)
      (fun a ha => (hB.mem (Site.same p) ha).congr
        (Eventually.of_forall fun _ => List.contains_iff_mem.symm))
      (fun x => weight (L x)) (fun _ => localWeight hL)
  have hmiss : Settled p (fun x => (A x).all (fun k => !(B x).contains k) = true) :=
    (settledAll hA (fun x k => k ∉ B x)
      (fun _ ha => (hB.mem (Site.same p) ha).not)).congr
      (Eventually.of_forall fun _ => by
        simp only [List.all_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
          List.contains_iff_mem])
  have ht := localPickerDiv (Number.one p) ((Number.nat p 4).mul (Number.nat p ρ))
  unfold Table.rowMiss
  exact Number.ite (ht.lt hm)
    (Number.ite hmiss (((Number.one p).sub hm).pow n) (Number.zero p))
    (Number.zero p)

theorem potential {E : Env} {p : Path E} {L X} {c : E.Dom → Trapezoid}
    (hL : Series p (Site p) L)
    (hX : Series p (Series p (Site p)) X)
    (hm : ∀ a b, Site p a → Site p b →
      Settled p (fun x => finiteMeet (c x : Trapezoid).band.region (a x) (b x)))
    (ρ t n : ℕ) {A} (hA : Series p (Site p) A) :
    Number p (fun x => Table.rowsPotential (c x) ρ t (L x) (X x) n (A x)) := by
  unfold Table.rowsPotential
  let r := fun x => finiteMeet (c x).band.region
  have hrows := (hX.map (fun x => Table.rowMiss (L x).toFinset (weight (L x)) ρ n (A x))
    (fun _ hB => localRowMiss hL hA hB ρ n)).sum
  exact hrows.add
    (localPickerDiv (localPairMean hL hA r hm n) (localScale t (localRate hL r hm)))

end
end Lumii.PlaneCut.Ram.Local
