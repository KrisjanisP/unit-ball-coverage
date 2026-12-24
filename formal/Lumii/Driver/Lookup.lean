import Lumii.Driver.Indexed
import Lumii.Driver.Iterate

/-! An original label selects a record by one scan of a numbered tape. -/

namespace Lumii.Driver
noncomputable section

theorem lookup {X A B : Type} [Pack A] [Pack B]
    {n : X → ℕ} {a : X → A} {b : (x : X) → Fin (n x) → B} {z : X → B}
    (init : Circuit a z) (j : (x : X) → Fin (n x))
    (h : Circuit a (fun x => ((j x).val : ℝ))) :
    Computes 1 a (tape (order n) (fun x i => (b x i,(i.val:ℝ))))
      (fun x => b x (j x)) := by
  let step (x : X) (old : B) (i : Fin (n x)) := if i = j x then b x i else old
  let view (t : Σ x, B × Fin (n x)) :=
    (a t.1,t.2.1,b t.1 t.2.2,(t.2.2.val : ℝ))
  have v := Circuit.refl view
  have test : Test view (fun t => t.2.2 = j t.1) :=
    (v.snd.snd.snd.eq (v.fst.trans (h.pull fun t : Σ x, B × Fin (n x) => t.1))).congr
      fun t => by
        change (t.2.2.val : ℝ) = ((j t.1).val : ℝ) ↔ t.2.2 = j t.1
        constructor
        · intro e
          apply Fin.ext
          exact_mod_cast e
        · intro e
          rw [e]
  refine (accumulate (order n) step init
    (test.cond v.snd.snd.fst v.snd.fst)).congr ?_
  intro x
  have fold (L : List (Fin (n x))) (old : B) :
      L.foldl (step x) old = if j x ∈ L then b x (j x) else old := by
    induction L generalizing old with
    | nil => simp
    | cons i L ih =>
      rw [List.foldl_cons, ih]
      by_cases hi : i = j x
      · subst i
        simp [step]
      · simp [step, hi, Ne.symm hi]
  rw [fold]
  simp [order]

end
end Lumii.Driver
