import Lumii.PlaneCut.Ram.Local.Geo
import Lumii.PlaneCut.Ram.Local.Series
import Lumii.PlaneCut.Ram.Local.Sort
import Lumii.PlaneCut.Reduce.SelectCost

namespace Lumii.PlaneCut.Ram.Local
noncomputable section
open Generator Filter Reduce
open scoped Classical

theorem Bunch.keys {E : Env} {p : Path E} {H} (h : Bunch p (Site p) H) :
    Series p (Site p) (fun x => Listing.enumerate (H x)) :=
  h.sorted (LinearOrder.lift' Listing.keyTuple Listing.keyTuple_injective)
    (fun _ _ ha hb => ha.le hb) _
    fun x => ⟨Listing.nodup (H x), Listing.key_order (H x), fun _ => Listing.mem⟩

private theorem siteCongr {E : Env} {p : Path E} {a b : E.Dom → Key}
    (ha : Site p a) (e : ∀ᶠ x in p.F, a x = b x) : Site p b :=
  ⟨fun i => (ha.1 i).congr (e.mono fun _ hx => congrArg (fun k : Key => k.1 i) hx),
    ha.2.congr (e.mono fun _ hx => congrArg Prod.snd hx)⟩

private theorem siteHeadD {E : Env} {p : Path E} {K : E.Dom → List Key}
    (h : Series p (Site p) K) : Site p (fun x => (K x).headD (0, 0)) := by
  obtain ⟨fs, hf, he⟩ := h
  cases fs with
  | nil =>
    have hzero : Site p (fun _ => (0, 0)) := ⟨fun _ => Number.zero p, Number.zero p⟩
    exact siteCongr hzero (he.mono fun x hx => by rw [hx]; rfl)
  | cons a fs =>
    exact siteCongr (hf a List.mem_cons_self) (he.mono fun x hx => by rw [hx]; rfl)

/-- The default key only totalizes the initial head. Selection discards the empty pool. -/
private def greedyList (K : List Key) (V : ℕ → List Key → ℝ) : ℕ → List Key → List Key
  | 0, A => A
  | n+1, A =>
    let k := K.foldl (fun b a => if V n (a :: A) < V n (b :: A) then a else b)
      (K.headD (0, 0))
    greedyList K V n (k :: A)

private theorem greedyList_eq (P : Finset Key) (hp : P.Nonempty)
    (V : ℕ → List Key → ℝ) (n : ℕ) (A : List Key) :
    greedyList (Listing.enumerate P) V n A = Sample.greedy P hp V n A := by
  have hhead : (Listing.enumerate P).headD (0, 0) =
      (Listing.enumerate P).head (Listing.ne_nil hp) := by
    simp only [List.headD_eq_head?_getD, List.head?_eq_some_head (Listing.ne_nil hp),
      Option.getD_some]
  induction n generalizing A with
  | zero => rfl
  | succ n ih =>
    simp only [greedyList, Sample.greedy, Sample.pick, hhead, ih]

theorem select {E : Env} {p : Path E} {L : E.Dom → List Key}
    (hL : Series p (Site p) L) (c : E.Dom → Trapezoid) (ρ j : ℕ)
    (X : E.Dom → List (List Key))
    (hV : ∀ n A, Series p (Site p) A →
      Number p (fun x => Table.rowsPotential (c x) ρ (4*ρ*j) (L x) (X x) n (A x))) :
    Bunch p (Site p) (fun x => (Table.select (c x) ρ j (L x) (X x)).1) := by
  let t := 4*ρ*j
  let K (x : E.Dom) := Listing.enumerate (L x).toFinset
  let V (x : E.Dom) := Table.rowsPotential (c x) ρ t (L x) (X x)
  have hK : Series p (Site p) K := hL.toFinset.keys
  have hs (n : ℕ) (A : E.Dom → List Key) (hA : Series p (Site p) A) :
      Series p (Site p) (fun x => greedyList (K x) (V x) n (A x)) := by
    induction n generalizing A with
    | zero => exact hA
    | succ n ih =>
      let step (x : E.Dom) (b a : Key) :=
        if V x n (a :: A x) < V x n (b :: A x) then a else b
      have hstep (b a : E.Dom → Key) (hb : Site p b) (ha : Site p a) :
          Site p (fun x => step x (b x) (a x)) := by
        have hlt : Settled p (fun x => V x n (a x :: A x) < V x n (b x :: A x)) :=
          (hV n _ (Series.cons ha hA)).lt (hV n _ (Series.cons hb hA))
        rcases hlt with yes | no
        · exact siteCongr ha (yes.mono fun _ hx => (ite_eq_left hx).symm)
        · exact siteCongr hb (no.mono fun _ hx => (ite_eq_right hx).symm)
      have hk : Site p (fun x => (K x).foldl (step x) ((K x).headD (0, 0))) :=
        hK.foldl step hstep (siteHeadD hK) (fun _ _ => siteCongr)
      exact ih _ (Series.cons hk hA)
  obtain ⟨m, hm⟩ := hL.length
  cases m with
  | zero =>
    refine ⟨fun _ => [], Series.nil .., ?_⟩
    filter_upwards [hm] with x hx z
    have hempty : L x = [] := List.length_eq_zero_iff.mp hx
    simp [Table.select, hempty]
  | succ m =>
    refine ⟨_, hs t _ (Series.nil ..), ?_⟩
    filter_upwards [hm] with x hx z
    have hp : (L x).toFinset.Nonempty := (List.toFinset_nonempty_iff _).mpr (by
      intro h
      simp [h] at hx)
    simp only [Table.select, dite_eq_left hp, Table.draws_spec, List.mem_toFinset, K, V, t,
      greedyList_eq _ hp]

end
end Lumii.PlaneCut.Ram.Local
