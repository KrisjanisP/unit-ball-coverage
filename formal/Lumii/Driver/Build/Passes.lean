import Lumii.Driver.Build.Arithmetic
import Lumii.Driver.Build.Tape
import Lumii.Driver.Passes

/-! Compile sums, upper bounds, and weighted tests over an enumerated tape. -/

open Lumii.Reduction Lumii.SphereChart

namespace Lumii.Driver.Build

variable {X A B H : Type} [Pack A] [Pack B] [Pack H]
  {I : X → Type} {a : X → A} {b : (x : X) → I x → B}

private def rowValue (u : Net (A × B) ℝ) : Net (A × ℝ × B) ℝ :=
  let i := Net.refl (A × ℝ × B)
  (i.fst.pair i.snd.snd).trans u

def Net.total (u : Net (A × B) ℝ) : Cmd A ℝ :=
  let i := Net.refl (A × ℝ × B)
  accumulateCode (Net.zero A) (i.snd.fst.add (rowValue u))

def Net.upper (u : Net (A × B) ℝ) : Cmd A ℝ :=
  let i := Net.refl (A × ℝ × B)
  let m := accumulateCode (Net.zero A) (i.snd.fst.max (rowValue u))
  m.after ((Net.one (A × ℝ)).add (Net.refl (A × ℝ)).snd)

def probeCode (v : Net A H) (p : Guard (A × B)) (w : Net (A × B) ℝ) : Cmd A (H × ℝ) :=
  v.compute.pair (p.cond w (Net.zero (A × B))).total

private theorem row_value {u : Net (A × B) ℝ} {f : (x : X) → I x → ℝ}
    (hc : u.Rep (fun t : Σ x, I x => (a t.1,b t.1 t.2)) (fun t => f t.1 t.2)) :
    (rowValue u).Rep (fun t : Σ x, ℝ × I x => (a t.1,t.2.1,b t.1 t.2.2))
      (fun t => f t.1 t.2.2) := by
  have i := Net.Rep.refl (fun t : Σ x, ℝ × I x => (a t.1,t.2.1,b t.1 t.2.2))
  exact (i.fst.pair i.snd.snd).trans (hc.pull (fun t : Σ x, ℝ × I x => ⟨t.1,t.2.2⟩))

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

theorem total {u : Net (A × B) ℝ} (L : (x : X) → List (I x)) (hL : Enumerates L)
    (f : (x : X) → I x → ℝ)
    (hc : u.Rep (fun t : Σ x, I x => (a t.1,b t.1 t.2)) (fun t => f t.1 t.2)) :
    u.total.Rep 1 a (tape L b) (fun x => ∑ i, f x i) := by
  have i := Net.Rep.refl (fun t : Σ x, ℝ × I x => (a t.1,t.2.1,b t.1 t.2.2))
  refine (Build.accumulate L (fun x (v : ℝ) j => v + f x j) (Net.Rep.zero a)
    (i.snd.fst.add (row_value hc))).congr ?_
  intro x
  rw [fold_sum,zero_add,((hL x).map (f x)).sum_eq,Finset.sum_map_toList]

theorem upper {u : Net (A × B) ℝ} (L : (x : X) → List (I x)) (hL : Enumerates L)
    (f : (x : X) → I x → ℝ)
    (hc : u.Rep (fun t : Σ x, I x => (a t.1,b t.1 t.2)) (fun t => f t.1 t.2)) :
    u.upper.Rep 1 a (tape L b) (fun x => above (f x)) := by
  have i := Net.Rep.refl (fun t : Σ x, ℝ × I x => (a t.1,t.2.1,b t.1 t.2.2))
  have hm := Build.accumulate L (fun x (v : ℝ) j => max v (f x j)) (Net.Rep.zero a)
    (i.snd.fst.max (row_value hc))
  let m x := (L x).foldl (fun v i => max v (f x i)) 0
  let view x := (a x,m x)
  refine hm.after (((Net.Rep.one view).add (Net.Rep.refl view).snd).congr ?_)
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

theorem probe {V : Net A H} {p : Guard (A × B)} {W : Net (A × B) ℝ}
    (L : (x : X) → List (I x)) (hL : Enumerates L) (v : X → H)
    (P : (x : X) → I x → Prop) (w : (x : X) → I x → ℝ)
    (hv : V.Rep a v)
    (hp : p.Rep (fun t : Σ x, I x => (a t.1,b t.1 t.2)) (fun t => P t.1 t.2))
    (hw : W.Rep (fun t : Σ x, I x => (a t.1,b t.1 t.2)) (fun t => w t.1 t.2)) :
    (probeCode V p W).Rep 1 a (tape L b) (fun x => (v x,sumAt (P x) (w x))) := by
  classical
  exact (hv.compute _ 1).pair (Build.total L hL (fun x => select (P x) (w x))
    (hp.cond hw (Net.Rep.zero _)))

end Lumii.Driver.Build
