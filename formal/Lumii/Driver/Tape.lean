import Lumii.Driver.Stream

/-!
Use a scan to accumulate a value, or to prepare a new tape for a
subroutine. In the latter case the old rows are stored under the operands
of the callee and recovered by a second scan.
-/

namespace Lumii.Driver
noncomputable section
variable {X A B C H : Type} [Pack A] [Pack B] [Pack C] [Pack H]
  {I : X → Type} {a : X → A} {b : (x : X) → I x → B} {c : (x : X) → I x → C}
  {h : X → H} {k : ℕ}

def blank (X : Type) : X → Unit := fun _ => ()

theorem accumulate (L : (x : X) → List (I x)) (step : (x : X) → H → I x → H)
    (init : Circuit a h)
    (hc : Circuit (fun t : Σ x, H × I x => (a t.1,t.2.1,b t.1 t.2.2))
      (fun t => step t.1 t.2.1 t.2.2)) :
    Computes 1 a (tape L b) (fun x => (L x).foldl (step x) (h x)) := by
  have hr := stream L a h (fun _ _ => ()) b b (fun _ _ => ()) step (by
    let view := fun t : Σ x, H × I x => (a t.1,t.2.1,(),b t.1 t.2.2)
    have i := Circuit.refl view
    have j := i.fst.pair (i.snd.fst.pair i.snd.snd.snd)
    exact (j.trans hc).pair (i.snd.snd.snd.pair (Circuit.unit view)))
  rw [saved_unit,saved_unit] at hr
  have i := Circuit.refl (fun x => (a x,(L x).foldl (step x) (h x)))
  exact Flow.seq (((Circuit.refl a).pair init).compute (tape L b) 1)
    (Flow.seq hr (i.snd.compute (tape L b) 1))

theorem backup (L : (x : X) → List (I x))
    (hc : Circuit (fun t : Σ x, I x => (a t.1,b t.1 t.2)) (fun t => c t.1 t.2)) :
    Flow 1 (len (tape L b)) (layout a (tape L b)) (saved a (tape L c) (tape L b)) := by
  let view := fun t : Σ x, I x => (a t.1,(),b t.1 t.2)
  have i := Circuit.refl view
  have r := remap (a := a) (p := fun _ _ => ()) (b := b) (c := c) (d := b) L
    (((i.fst.pair i.snd.snd).trans hc).pair i.snd.snd)
  rwa [saved_unit] at r

theorem recover (L : (x : X) → List (I x)) (a : X → A)
    (b : (x : X) → I x → B) (c : (x : X) → I x → C) :
    Flow 1 (len (tape L b)) (saved a (tape L c) (tape L b)) (layout a (tape L b)) := by
  let view := fun t : Σ x, I x => (a t.1,b t.1 t.2,c t.1 t.2)
  have i := Circuit.refl view
  have r := remap (a := a) (p := b) (b := c) (c := b) (d := fun _ _ => ()) L
    (i.snd.fst.pair (Circuit.unit view))
  rw [saved_unit] at r
  exact r.congr (by simp [len]) (fun _ _ => rfl) (fun _ _ => rfl)

theorem Computes.onTape (L : (x : X) → List (I x)) (hk : 1 ≤ k)
    (hsub : Computes k a (tape L c) h)
    (hc : Circuit (fun t : Σ x, I x => (a t.1,b t.1 t.2)) (fun t => c t.1 t.2)) :
    Computes k a (tape L b) h := by
  have r := Flow.spare hsub (fun x => rows (tape L b x)) (width B) (by
    intro x
    simp only [len,rows_length,tape_length,Nat.mul_succ]
    omega)
  refine Flow.seq ((backup L hc).weaken hk) (Flow.seq ?_ ((recover L h b c).weaken hk))
  exact r.congr (by simp [len]) (fun _ _ => rfl) (fun _ _ => rfl)

/-- Restore a row tape after a subprogram that consumes every input row.
The subprogram starts with no header and leaves just its result. -/
theorem restore (L : (x : X) → List (I x)) (hk : 1 ≤ k)
    (hr : Flow k (len (tape L b)) (fun x s => ⟨s,rows (tape L b x),[],[]⟩)
      (fun x s => ⟨words (h x) ++ s,[],[],[]⟩)) :
    Computes k (blank X) (tape L b) h := by
  let V := tape L b
  let U := tape L (fun _ _ => ())
  let n (x : X) := ((V x).length : ℝ)
  let head := fun x => (h x,n x)
  have k₁ := backup (a := blank X) (b := b) (c := b) L
    (Circuit.refl (fun t : Σ x, I x => ((),b t.1 t.2))).snd
  have k₂ := hr.spare (fun x => n x :: rows (V x)) (1 + width B) (by
    intro x
    simp only [List.length_cons,rows_length,V,len,Nat.add_mul,one_mul,Nat.mul_succ]
    omega)
  have i := Circuit.refl head
  have k₃ := (header (i.snd.pair i.fst) U k).spare (fun x => rows (V x)) (width B) (by
    intro x
    simp only [rows_length,V,U,len,tape_length,Nat.mul_succ]
    omega)
  have k₄ := recover L h b (fun _ _ => ())
  refine Flow.seq (k₁.weaken hk) (Flow.seq (v := fun x s =>
    ⟨words (h x) ++ (n x :: (rows (V x) ++ s)),[],[],[]⟩) ?_
    (Flow.seq ?_ (k₄.weaken hk)))
  · exact k₂.congr (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
  · refine k₃.congr (by simp [len,U]) ?_ ?_
    · intros
      simp [head,U]
    · intros
      simp [head,U,saved,frame,n,V]

end
end Lumii.Driver
