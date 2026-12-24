import Lumii.Driver.Timed
import Lumii.Driver.Interface
import Lumii.Driver.Composition

/-!
Save a counted tape under a call that consumes it. The original rows are
available afterwards to construct the next query or report the labels.
-/

open Lumii.PlaneCut.Ram Lumii.PlaneCut.Ram.Scan Lumii.PlaneCut.Ram.Rewrite

namespace Lumii.Driver
noncomputable section

theorem countedCall {X B H : Type} [Pack B] [Pack H] {n : X → ℕ}
    (b : (x : X) → Fin (n x) → B) (h : X → H) {P : Machine} {T S : ℕ → ℕ}
    (run : ∀ x, RunsOn P (start () (b x)) ⟨words (h x),[],[],[]⟩ (T (n x)) (S (n x))) :
    Evaluates (fun i => T i + (i+1)) S (blank X) (tape (order n) b) h := by
  let V := tape (order n) b
  let U := tape (order n) (fun _ _ => ())
  let cnt (x : X) := (n x : ℝ)
  let head := fun x => (h x,cnt x)
  have ht : ∀ i, i+1 ≤ T i + (i+1) := fun _ => Nat.le_add_left _ _
  have k₁ := backup (a := blank X) (b := b) (c := b) (order n)
    (Circuit.refl (fun t : Σ x, Fin (n x) => ((),b t.1 t.2))).snd
  have i := Circuit.refl cnt
  have k₂ := (header (i.pair i) V 1).spare (fun x => rows (V x)) (width B) (by
    intro x
    simp only [rows_length,len,Nat.mul_succ]
    omega)
  have k₃ : Timed (fun i => T i + (i+1)) S (len V)
      (fun x s => ⟨cnt x :: cnt x :: (rows (V x) ++ s),rows (V x),[],[]⟩)
      (fun x s => ⟨words (h x) ++ (cnt x :: (rows (V x) ++ s)),[],[],[]⟩) := by
    refine ⟨call P,width B + 33,fun x s => ?_⟩
    have hv : (V x).length = n x := by simp [V,order]
    have hr : (call P).Runs
        ⟨cnt x :: cnt x :: (rows (V x) ++ s),rows (V x),[],[]⟩
        ⟨words (h x) ++ (cnt x :: (rows (V x) ++ s)),[],[],[]⟩
        (T (n x) + 31) (S (n x) + (cnt x :: (rows (V x) ++ s)).length + 31) := by
      simpa only [start,words_unit,List.cons_append,List.nil_append,cnt,V,tape,order]
        using (run x).relocate (cnt x :: (rows (V x) ++ s))
    refine hr.mono ?_ ?_
    · simp only [len,hv,Nat.add_mul]
      omega
    · simp only [len,List.length_cons,List.length_append,rows_length,hv,Nat.add_mul,Nat.mul_succ]
      omega
  have j := Circuit.refl head
  have k₄ := (header (j.snd.pair j.fst) U 1).spare (fun x => rows (V x)) (width B) (by
    intro x
    simp only [rows_length,V,U,len,tape_length,Nat.mul_succ]
    omega)
  have k₅ := recover (order n) h b (fun _ _ => ())
  refine (k₁.linear S ht).seq (Timed.seq ?_ (k₃.seq (Timed.seq ?_ (k₅.linear S ht))))
  · refine (k₂.linear S ht).congr (fun _ => rfl) ?_ ?_
    · intros; simp [saved,frame,blank,V,cnt,order]
    · intros; simp
  · refine (k₄.linear S ht).congr (by simp [len,U,V]) ?_ ?_
    · intros; simp [head,U]
    · intros; simp [head,U,V,saved,frame,cnt,order]

variable {X A B C H : Type} [Pack A] [Pack B] [Pack C] [Pack H]
    {I : X → Type} {a : X → A} {b : (x : X) → I x → B} {c : (x : X) → I x → C}
    {h : X → H} {T S : ℕ → ℕ}

theorem Evaluates.onTape (L : (x : X) → List (I x)) (ht : ∀ i, i+1 ≤ T i)
    (hsub : Evaluates T S a (tape L c) h)
    (hc : Circuit (fun t : Σ x, I x => (a t.1,b t.1 t.2)) (fun t => c t.1 t.2)) :
    Evaluates T S a (tape L b) h := by
  have r := Timed.spare hsub (fun x => rows (tape L b x)) (width B) (by
    intro x
    simp only [len,rows_length,tape_length,Nat.mul_succ]
    omega)
  refine Timed.seq ((backup L hc).linear S ht) (Timed.seq ?_ ((recover L h b c).linear S ht))
  exact r.congr (by simp [len]) (fun _ _ => rfl) (fun _ _ => rfl)

end
end Lumii.Driver
