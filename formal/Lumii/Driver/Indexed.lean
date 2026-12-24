import Lumii.Driver.Interface

/-! Map each row with its original index available as a scalar. Save the
input, emit every index in order from a tape of zero-width rows, then
combine the two tapes in a single pass. -/

namespace Lumii.Driver
noncomputable section

theorem indexed {X A B C : Type} [Pack A] [Pack B] [Pack C]
    {n : X → ℕ} {a : X → A} {b : (x : X) → Fin (n x) → B}
    {c : (x : X) → Fin (n x) → C}
    (hc : Circuit (fun t : Σ x, Fin (n x) => (a t.1,b t.1 t.2,(t.2.val:ℝ)))
      (fun t => c t.1 t.2)) :
    Flow 1 n (layout a (tape (order n) b)) (layout (blank X) (tape (order n) c)) := by
  let head (x : X) := ((n x : ℝ),a x)
  let V := tape (order n) b
  let u (x : X) (_ : Fin (n x)) := ()
  let idx (x : X) (i : Fin (n x)) := (i.val : ℝ)
  have i := Circuit.refl head
  have init := header (i.fst.pair i) V 1
  have save := backup (a := head) (b := b) (c := u) (order n) (Circuit.unit _)
  have tag := (labels head u (fun _ _ => true) (Circuit.bool _ true)).spare
    (fun x => rows (V x)) (width B) (by
      intro x
      simp only [rows_length,V,tape_length,order,List.length_finRange]
      exact Nat.mul_le_mul_left _ (Nat.le_succ _))
  have realRows (l : List ℝ) : rows l = l := by
    induction l with
    | nil => rfl
    | cons t l ih => exact congrArg (List.cons t) ih
  have mid : Flow 1 n (saved head (tape (order n) u) V) (saved a (tape (order n) idx) V) := by
    refine tag.congr (fun _ => rfl) (fun _ _ => rfl) ?_
    intro x s
    simp [saved,frame,head,indices,realRows,tape,order,idx]
  have write := remap (a := a) (p := b) (b := idx) (c := c) (d := u) (order n)
    (hc.pair (Circuit.unit _))
  rw [saved_unit] at write
  have done := (Circuit.unit a).compute (tape (order n) c) 1
  refine Flow.seq ?_ (Flow.seq (save.congr (by simp [len,order]) (fun _ _ => rfl)
    (fun _ _ => rfl)) (mid.seq (Flow.seq (write.congr (by simp [len,order])
      (fun _ _ => rfl) (fun _ _ => rfl)) ?_)))
  · refine init.congr (by simp [len,V,order]) ?_ ?_ <;> intros <;>
      simp [layout,frame,head,V,order]
  · exact Flow.congr done (by simp [len,order]) (fun _ _ => rfl) (fun _ _ => rfl)

end
end Lumii.Driver
