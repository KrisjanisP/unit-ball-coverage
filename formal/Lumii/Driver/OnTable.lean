import Lumii.Driver.Tabulate
import Lumii.Driver.Iterate

namespace Lumii.Driver

/-- Tabulate the rows for a quadratic subroutine and restore the original tape. -/
theorem Computes.onTable {X A B C H : Type} [Pack A] [Pack B] [Pack C] [Pack H]
    {n : X → ℕ} {a : X → A} {b : (x : X) → Fin (n x) → B}
    {c : (x : X) → Fin (n x) → C} {h : X → H}
    (hsub : Computes 2 a (tape (order n) c) h)
    (hc : Computes 1 (fun t : Σ x, Fin (n x) => (a t.1,(t.2.val : ℝ)))
      (fun t => tape (order n) b t.1) (fun t => c t.1 t.2)) :
    Computes 2 a (tape (order n) b) h := by
  let L := order n
  have pre : Flow 2 (len (tape L b)) (layout a (tape L b))
      (saved a (tape L b) (tape L c)) :=
    (tabulate hc).congr (by simp [len,L,order]) (fun _ _ => rfl) (fun _ _ => rfl)
  let view := fun t : Σ x, Fin (n x) => (a t.1,c t.1 t.2,b t.1 t.2)
  have i := Circuit.refl view
  have swap := remap (a := a) (p := c) (b := b) (c := c) (d := b) L i.snd
  have r := Flow.spare hsub (fun x => rows (tape L b x)) (width B) (by
    intro x
    simp only [len,rows_length,tape_length,Nat.mul_succ,L]
    omega)
  refine pre.seq ((swap.weaken (by decide : 1 ≤ 2)).seq
    (Flow.seq ?_ ((recover L h b c).weaken (by decide))))
  exact r.congr (by simp [len,L]) (fun _ _ => rfl) (fun _ _ => rfl)

end Lumii.Driver
