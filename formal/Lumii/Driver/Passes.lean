import Lumii.Driver.Tape
import Lumii.Driver.Arithmetic
import Lumii.Reduction.Search
import Lumii.CapFrame

/-!
Sums and maxima over an arbitrary enumeration of the labels. The
same bounds hold on the empty tape, where the accumulator is unchanged.
-/

open Lumii.Reduction Lumii.SphereChart

namespace Lumii.Driver
noncomputable section
variable {X A B H : Type} [Pack A] [Pack B] [Pack H]
  {I : X → Type} {a : X → A} {b : (x : X) → I x → B}

theorem Circuit.check {p : X → Prop} {g : X → H} (h : Circuit a g) (ht : Test g p) :
    Test a p := by
  classical
  exact (h.trans ht.decide).isTrue.congr fun _ => decide_eq_true_iff

private theorem fold_sum {J : Type} (L : List J) (f : J → ℝ) (s : ℝ) :
    L.foldl (fun u i => u + f i) s = s + (L.map f).sum := by
  induction L generalizing s with
  | nil => simp
  | cons i l ih => simp only [List.foldl_cons,ih,List.map_cons,List.sum_cons,add_assoc]

private theorem fold_max {J : Type} (L : List J) (f : J → ℝ) (s u : ℝ) :
    L.foldl (fun v i => max v (f i)) s ≤ u ↔ s ≤ u ∧ ∀ i ∈ L, f i ≤ u := by
  induction L generalizing s with
  | nil => simp
  | cons i l ih => simp [ih,max_le_iff,and_assoc]

variable [∀ x, Fintype (I x)]

def Enumerates (L : (x : X) → List (I x)) := ∀ x, (L x).Perm Finset.univ.toList

theorem Enumerates.all {L : (x : X) → List (I x)} (hL : Enumerates L) (x : X) (i : I x) :
    i ∈ L x := (hL x).mem_iff.mpr (by simp)

theorem total (L : (x : X) → List (I x)) (hL : Enumerates L) (f : (x : X) → I x → ℝ)
    (hc : Circuit (fun t : Σ x, I x => (a t.1,b t.1 t.2)) (fun t => f t.1 t.2)) :
    Computes 1 a (tape L b) (fun x => ∑ i, f x i) := by
  refine (accumulate (b := b) L (fun x (u : ℝ) i => u + f x i) (Circuit.zero a) ?_).congr ?_
  · have i := Circuit.refl (fun t : Σ x, ℝ × I x => (a t.1,t.2.1,b t.1 t.2.2))
    exact i.snd.fst.add ((i.fst.pair i.snd.snd).trans
      (hc.pull (fun t : Σ x, ℝ × I x => ⟨t.1,t.2.2⟩)))
  · intro x
    rw [fold_sum,zero_add,((hL x).map (f x)).sum_eq,Finset.sum_map_toList]

theorem upper (L : (x : X) → List (I x)) (hL : Enumerates L) (f : (x : X) → I x → ℝ)
    (hc : Circuit (fun t : Σ x, I x => (a t.1,b t.1 t.2)) (fun t => f t.1 t.2)) :
    Computes 1 a (tape L b) (fun x => above (f x)) := by
  let m x := (L x).foldl (fun v i => max v (f x i)) 0
  have hm : Computes 1 a (tape L b) m := by
    refine accumulate L (fun x (v : ℝ) i => max v (f x i)) (Circuit.zero a) ?_
    have i := Circuit.refl (fun t : Σ x, ℝ × I x => (a t.1,t.2.1,b t.1 t.2.2))
    exact i.snd.fst.max ((i.fst.pair i.snd.snd).trans
      (hc.pull (fun t : Σ x, ℝ × I x => ⟨t.1,t.2.2⟩)))
  let u := fun x => (a x,m x)
  apply hm.after
  apply ((Circuit.one u).add (Circuit.refl u).snd).congr
  intro x
  unfold above
  congr 1
  apply le_antisymm
  · change m x ≤ _
    unfold m
    rw [fold_max]
    exact ⟨Finset.le_max' _ _ (by simp),fun i _ => Finset.le_max' _ _ (by simp)⟩
  · have h := (fold_max (L x) (f x) 0 (m x)).mp le_rfl
    refine Finset.max'_le _ _ _ ?_
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact h.1
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hy
    exact h.2 i (hL.all x i)

theorem probe (L : (x : X) → List (I x)) (hL : Enumerates L) (v : X → H)
    (P : (x : X) → I x → Prop) (w : (x : X) → I x → ℝ)
    (hv : Circuit a v)
    (hp : Test (fun t : Σ x, I x => (a t.1,b t.1 t.2)) (fun t => P t.1 t.2))
    (hw : Circuit (fun t : Σ x, I x => (a t.1,b t.1 t.2)) (fun t => w t.1 t.2)) :
    Computes 1 a (tape L b) (fun x => (v x,sumAt (P x) (w x))) := by
  classical
  exact (hv.compute _ 1).pair (total L hL (fun x => select (P x) (w x))
    (hp.cond hw (Circuit.zero _)))

end
end Lumii.Driver
