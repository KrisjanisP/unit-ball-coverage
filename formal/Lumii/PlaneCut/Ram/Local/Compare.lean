import Lumii.PlaneCut.Ram.Local.Data

namespace Lumii.PlaneCut.Ram.Local
noncomputable section
open Generator Filter

variable {E : Env} {p : Path E} {α : Type*} {P : (E.Dom → α) → Prop}
    {L M : E.Dom → List α}

theorem Same.series (he : Same p P) : Same p (Series p P) := by
  intro L M hL hM
  obtain ⟨fs, hf, hL⟩ := hL
  obtain ⟨gs, hg, hM⟩ := hM
  have hs : Settled p (fun x => fs.map (fun f => f x) = gs.map (fun g => g x)) := by
    clear hL hM
    induction fs generalizing gs with
    | nil =>
      cases gs with
      | nil => exact Or.inl (Eventually.of_forall fun _ => rfl)
      | cons g gs => exact Or.inr (Eventually.of_forall fun _ => by simp)
    | cons f fs ih =>
      cases gs with
      | nil => exact Or.inr (Eventually.of_forall fun _ => by simp)
      | cons g gs =>
        have hhead := he (hf f (List.mem_cons_self ..)) (hg g (List.mem_cons_self ..))
        have htail := ih (fun z hz => hf z (List.mem_cons_of_mem _ hz)) gs
          (fun z hz => hg z (List.mem_cons_of_mem _ hz))
        exact (hhead.and htail).congr
          (Eventually.of_forall fun _ => by simp only [List.map_cons, List.cons.injEq])
  exact hs.congr (by filter_upwards [hL, hM] with x hx hy; rw [hx, hy])

theorem Series.mem (h : Series p P L) (he : Same p P) {a} (ha : P a) :
    Settled p (fun x => a x ∈ L x) := by
  obtain ⟨fs, hf, hL⟩ := h
  have hs : Settled p (fun x => a x ∈ fs.map (fun f => f x)) := by
    clear hL
    induction fs with
    | nil => exact Or.inr (Eventually.of_forall fun _ => by simp)
    | cons f fs ih =>
      have hhead := he ha (hf f (List.mem_cons_self ..))
      have htail := ih (fun z hz => hf z (List.mem_cons_of_mem _ hz))
      exact (hhead.or htail).congr
        (Eventually.of_forall fun _ => by simp only [List.map_cons, List.mem_cons])
  exact hs.congr (hL.mono fun _ hx => by rw [hx])

theorem Series.dedup [DecidableEq α] (h : Series p P L) (he : Same p P) :
    Series p P (fun x => (L x).dedup) := by
  obtain ⟨fs, hf, hL⟩ := h
  have hs : Series p P (fun x => (fs.map (fun f => f x)).dedup) := by
    clear hL
    induction fs with
    | nil => exact ⟨[], by simp, Eventually.of_forall fun _ => rfl⟩
    | cons f fs ih =>
      have hhead := hf f (List.mem_cons_self ..)
      have htail : ∀ z ∈ fs, P z := fun z hz => hf z (List.mem_cons_of_mem _ hz)
      have ht : Series p P (fun x => fs.map (fun f => f x)) :=
        ⟨fs, htail, Eventually.of_forall fun _ => rfl⟩
      obtain ⟨gs, hg, hd⟩ := ih htail
      rcases ht.mem he hhead with hm | hm
      · refine ⟨gs, hg, ?_⟩
        filter_upwards [hm, hd] with x hx hy
        simpa only [List.map_cons, List.dedup_cons', List.mem_dedup, ite_eq_left hx] using hy
      · refine ⟨f :: gs, ?_, ?_⟩
        · intro z hz
          rcases List.mem_cons.mp hz with rfl | hz
          · exact hhead
          · exact hg z hz
        · filter_upwards [hm, hd] with x hx hy
          simpa only [List.map_cons, List.dedup_cons', List.mem_dedup, ite_eq_right hx]
            using congrArg (List.cons (f x)) hy
  obtain ⟨gs, hg, hd⟩ := hs
  exact ⟨gs, hg, by filter_upwards [hL, hd] with x hx hy; rw [hx]; exact hy⟩

theorem Series.count [DecidableEq α] (h : Series p P L) (he : Same p P) {a} (ha : P a) :
    Frozen p (fun x => (L x).count (a x)) := by
  obtain ⟨fs, hf, hL⟩ := h
  have hs : Frozen p (fun x => (fs.map (fun f => f x)).count (a x)) := by
    clear hL
    induction fs with
    | nil => exact ⟨0, Eventually.of_forall fun _ => rfl⟩
    | cons f fs ih =>
      obtain ⟨n, hn⟩ := ih (fun z hz => hf z (List.mem_cons_of_mem _ hz))
      rcases he (hf f (List.mem_cons_self ..)) ha with hEq | hNe
      · refine ⟨n + 1, ?_⟩
        filter_upwards [hEq, hn] with x hx hy
        simp only [List.map_cons, List.count_cons, beq_iff_eq, ite_eq_left hx, hy]
      · refine ⟨n, ?_⟩
        filter_upwards [hNe, hn] with x hx hy
        simp only [List.map_cons, List.count_cons, beq_iff_eq, ite_eq_right hx, hy, Nat.add_zero]
  exact hs.congr (hL.mono fun _ hx => by rw [hx])

end
end Lumii.PlaneCut.Ram.Local
