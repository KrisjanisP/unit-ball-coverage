import Lumii.PlaneCut.Ram.Stack

namespace Lumii.PlaneCut.Ram

/-- Single-instruction transitions implement each successfully executed prefix. -/
theorem run_iterate {n : ℕ} {α : Type} (v : Fin n → ℝ) (code : List (Inst n))
    (f : α → α) (atPC : ℕ → List ℝ → α)
    (h : ∀ (i : ℕ) (s t : List ℝ) (op : Inst n), code[i]? = some op →
      run v [op] s = some t → f (atPC i s) = atPC (i + 1) t)
    (p : List (Inst n)) (hp : p <+: code) (s t : List ℝ)
    (he : run v p s = some t) : f^[p.length] (atPC 0 s) = atPC p.length t := by
  induction p using List.reverseRecOn generalizing t with
  | nil =>
      have hst : s = t := Option.some.inj he
      subst t
      rfl
  | append_singleton p op ih =>
      have hp' : p <+: code := (List.prefix_append p [op]).trans hp
      have hop : code[p.length]? = some op := by
        obtain ⟨suffix, hcode⟩ := hp
        rw [← hcode, List.append_assoc, List.getElem?_append_right (Nat.le_refl _)]
        simp
      rw [run_append] at he
      cases hm : run v p s with
      | none => simp [hm] at he
      | some mid =>
          have hlast : run v [op] mid = some t := by simpa [hm] using he
          rw [List.length_append, List.length_singleton, Function.iterate_succ_apply',
            ih hp' mid hm]
          exact h p.length mid t op hop hlast

end Lumii.PlaneCut.Ram
