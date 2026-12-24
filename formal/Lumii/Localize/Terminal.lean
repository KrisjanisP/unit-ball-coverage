import Lumii.Localize.Search
import Lumii.Driver.Build.Solver

/-!
Run placement with the incumbent protected below the empty header. Compare
the incumbent first to preserve ties, then consume the leaf and its count.
-/

open Lumii.Driver Lumii.Driver.Build Lumii.PlaneCut.Ram Lumii.ScoreBound

namespace Lumii.Localize

private def drainCode (A B : Type) [Pack A] [Pack B] : Part :=
  let u := Net.unit (A × Unit × Unit × B)
  (u.pair (u.pair u)).forward

private theorem drain_run {X A B : Type} [Pack A] [Pack B] (a : X → A) (L : X → List B) :
    Executes 1 (len L) (layout a L) (fun x s => ⟨words (a x) ++ s,[],[],[]⟩)
      (drainCode A B) := by
  have u := Net.Rep.unit (fun t : Σ x : X, Unit × B => (a t.1,t.2.1,(),t.2.2))
  have pass := Build.forward (I := fun _ => B) L a (blank X) (fun _ _ => ()) (fun _ => id)
    (fun _ _ => ()) (fun _ _ => ()) (fun _ _ _ => ()) (u.pair (u.pair u))
  refine pass.congr (fun _ => rfl) ?_ ?_ <;> intros <;> simp [layout,frame,blank]

def terminalCode (M : Scan.Machine) (d : ℕ) : Part :=
  let main := placementCode (planeCode M) (capCode M) d
  let i := Net.refl (Winner (d+2) × Winner (d+2))
  main.part.seq ((i.snd.best i.fst).compute.part.seq (drainCode (Winner (d+2)) (BallRow (d+2))))

private structure LeafCase (D : ℕ) where
  n : ℕ
  p : Fin n → Point D
  w : Fin n → ℝ
  hw : ∀ i, 0 ≤ w i
  a : Winner D

theorem terminal_run (d : ℕ) :
    ∃ C : ℕ, ∀ {I : Type} (p : I → Point (d+2)) (w : I → ℝ), (∀ i, 0 ≤ w i) →
      ∀ (L : List I) (a : Winner (d+2)) (s : List ℝ),
        (terminalCode Fast.solver d).Runs (frame a (L.map (input p w)) s)
          ⟨words (PlaneCut.best a (probe d p w L)) ++ s,[],[],[]⟩
          (C * (L.length+1)^(d+2)) (C * (L.length+1) + s.length) := by
  let X := LeafCase (d+2)
  let n (x : X) := x.n
  let V := tape (order n) (fun x => input x.p x.w)
  let z (x : X) := answer d x.p (fun _ => 1) (fun _ => true) x.w
  let win (x : X) := PlaneCut.best x.a (z x)
  have hp : PlaneRep (planeCode Fast.solver) := @Build.plane
  have hc : CapRep (capCode Fast.solver) := @Build.capMachine
  have main := Build.placementMachine hp hc (order n) (order_all n) d (fun x => x.p)
    (fun _ _ => 1) (fun _ _ => true) (fun x => x.w) (fun x => x.hw)
  have saved := main.executes.spare (fun x => words x.a) (width (Winner (d+2))) (by
    intro x
    rw [words_length]
    exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  have body : Executes (d+2) (len V) (layout (fun x => x.a) V)
      (layout (fun x => (z x,x.a)) V)
      (placementCode (planeCode Fast.solver) (capCode Fast.solver) d).part := by
    refine saved.congr (fun _ => rfl) (fun _ _ => rfl) ?_
    intro x s
    simp only [layout,frame,words_prod,List.append_assoc]
    rfl
  have i := Net.Rep.refl (fun x => (z x,x.a))
  have cmp := (i.snd.best i.fst).compute V (d+2)
  have done : Executes (d+2) n (layout (fun x => x.a) V)
      (fun x s => ⟨words (win x) ++ s,[],[],[]⟩) (terminalCode Fast.solver d) :=
    (body.seq (cmp.executes.seq ((drain_run win V).weaken (by omega)))).congr
      (by simp [len,V,order]) (fun _ _ => rfl) (fun _ _ => rfl)
  obtain ⟨C,h⟩ := done
  refine ⟨C,fun {I} p w hw L a s => ?_⟩
  let x : X := ⟨L.length,p ∘ L.get,w ∘ L.get,fun i => hw (L.get i),a⟩
  have hv : V x = L.map (input p w) := by
    change (List.finRange L.length).map (input p w ∘ L.get) = _
    rw [← List.map_map,List.map_get_finRange]
  have run := h x s
  unfold layout at run
  rw [hv] at run
  exact run

end Lumii.Localize
