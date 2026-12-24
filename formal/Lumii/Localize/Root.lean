import Lumii.Localize.Tree

/-!
Preserve the original rows in input order once, before the first sort.
At return, restore them for the label pass, even when some weights vanish.
-/

open Lumii.Driver Lumii.Driver.Build Lumii.PlaneCut.Ram Lumii.ScoreBound
namespace Lumii.Localize

private def beginNet (D : ℕ) : Net ℝ (ℝ × Winner D × ℝ) :=
  let n := Net.refl ℝ
  let init := (Net.vzero ℝ D).pair (Net.one ℝ).neg
  n.pair (init.pair n)

def beginCode (D : ℕ) (B : Type) [Pack B] : Part :=
  (Net.refl (Unit × B)).snd.backup.seq (beginNet D).header

theorem begin_run (D : ℕ) (B : Type) [Pack B] :
    ∃ C : ℕ, ∀ (T : List B) (s : List ℝ),
      (beginCode D B).Runs (frame () T s)
        (frame ((0,-1) : Winner D) T ((T.length:ℝ) :: (rows T ++ s)))
        (C * (T.length+1)) (C * (T.length+1) + s.length) := by
  have copy := Build.backup (X := List B) (I := fun _ => B) (a := blank _)
    (b := fun _ => id) (c := fun _ => id) id
    (Net.Rep.refl (fun t : Σ _ : List B, B => ((),t.2))).snd
  let n (T : List B) := (T.length:ℝ)
  have i := Net.Rep.refl n
  have h : (beginNet D).Rep n (fun T => (n T,((0,-1) : Winner D),n T)) :=
    i.pair (((Net.Rep.vzero n D).pair (Net.Rep.one n).neg).pair i)
  have pre := (h.header id 1).spare (fun T => rows T) (width B) (by
    intro T
    rw [rows_length]
    exact Nat.mul_le_mul_left _ (Nat.le_succ _))
  obtain ⟨c,hc⟩ := copy
  obtain ⟨k,hk⟩ := pre
  refine ⟨c+k,fun T s => ?_⟩
  have first := hc T s
  have next := hk T s
  simp only [layout, saved, blank, tape, len, id_eq, List.map_id, pow_one, frame, words_unit,
    n, words_prod, words_real, List.cons_append, List.nil_append, List.append_assoc] at first next ⊢
  refine (first.join next).mono ?_ ?_ <;> rw [Nat.add_mul]
  omega

private def finishNet (D : ℕ) : Net (Winner D × ℝ) (ℝ × Winner D) :=
  let i := Net.refl (Winner D × ℝ)
  i.snd.pair (i.fst.best ((Net.vzero _ D).pair (Net.zero _)))

def finishCode (D : ℕ) (B : Type) [Pack B] : Part :=
  (finishNet D).header.seq (recoverCode (Winner D) B Unit)

theorem finish_run (D : ℕ) (B : Type) [Pack B] :
    ∃ C : ℕ, ∀ (a : Winner D) (T : List B) (s : List ℝ),
      (finishCode D B).Runs (returned a ((T.length:ℝ) :: (rows T ++ s)))
        (frame (PlaneCut.best a (0,0)) T s)
        (C * (T.length+1)) (C * (T.length+1) + s.length) := by
  let X := Winner D × List B
  let view (x : X) := (x.1,(x.2.length:ℝ))
  let z (x : X) := PlaneCut.best x.1 (0,0)
  have i := Net.Rep.refl view
  have h : (finishNet D).Rep view (fun x => ((x.2.length:ℝ),z x)) :=
    i.snd.pair (i.fst.best ((Net.Rep.vzero view D).pair (Net.Rep.zero view)))
  obtain ⟨c,hc⟩ := h.header (fun _ => ([] : List Unit)) 1
  obtain ⟨k,hk⟩ := Build.recover (I := fun _ : X => B) Prod.snd z
    (fun _ => id) (fun _ _ => ())
  refine ⟨c+width B+k,fun a T s => ?_⟩
  have first := hc (a,T) (rows T ++ s)
  have next := hk (a,T) s
  simp only [layout, saved, tape, len, List.map_id, List.length_map, pow_one, frame,
    returned, rows_unit, List.length_nil, Nat.zero_add, Nat.mul_one, view, words_prod,
    words_real, List.cons_append, List.nil_append, List.append_assoc, List.length_append,
    rows_length, z] at first next ⊢
  refine (first.join next).mono ?_ ?_ <;>
    simp only [Nat.add_mul, Nat.mul_succ] <;> omega

def rootCode (M : Scan.Machine) (d : ℕ) : Part :=
  let B := BallRow (d+2)
  (beginCode (d+2) B).seq
    ((treeCode M d (List.finRange (d+2))).seq (finishCode (d+2) B))

theorem root_run (d : ℕ) :
    ∃ C : ℕ, ∀ {n : ℕ} (p : Fin n → Point (d+2)) (w : Fin n → ℝ), (∀ i, 0 ≤ w i) →
      ∀ s : List ℝ,
        let T := (List.finRange n).map (input p w)
        (rootCode Fast.solver d).Runs (frame () T s)
          (frame (result d p w (List.finRange n)) T s)
          (C * (sorting n + count p)) (C * (n+1) + s.length) := by
  let B := BallRow (d+2)
  obtain ⟨H,hh⟩ := begin_run (d+2) B
  obtain ⟨K,hk⟩ := tree_bound d
  obtain ⟨M,hm⟩ := finish_run (d+2) B
  refine ⟨H+K+M+(width B+1),?_⟩
  intro n p w hw s T
  let t := (T.length:ℝ) :: (rows T ++ s)
  let z := sweep d p w (family p (List.finRange n)) (0,-1)
  have full := (hh T s).join ((hk p w hw (0,-1) t).join (hm z T s))
  have hl : T.length = n := by simp [T]
  have ht : t.length ≤ (width B+1)*(n+1) + s.length := by
    simp only [t, List.length_cons, List.length_append, rows_length, hl, Nat.add_mul,
      Nat.one_mul, Nat.mul_succ, B]
    omega
  rw [hl] at full
  refine full.mono ?_ ?_
  · have hs := (sorting_linear n).trans (Nat.le_add_right _ (count p))
    have h₁ := Nat.mul_le_mul_left H hs
    have h₂ := Nat.mul_le_mul_left M hs
    rw [Nat.add_mul (H+K+M), Nat.add_mul (H+K), Nat.add_mul H]
    omega
  · rw [Nat.add_mul (H+K+M), Nat.add_mul (H+K), Nat.add_mul H]
    omega

end Lumii.Localize
