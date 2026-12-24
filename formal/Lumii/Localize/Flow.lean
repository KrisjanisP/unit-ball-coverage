import Lumii.Localize.Sequential

/-!
The controller suspends a parent loop while it runs one window. A leaf
immediately calls the local solver and passes its stopped store onward.
Frame sizes count structural storage; the directory tails are shared.
-/

open Lumii.SphereChart Lumii.Driver Lumii.Driver.Consensus
open Lumii.Driver.Addressed Lumii.Driver.Addressed.Primitive
open Flat.Exchange
namespace Lumii.Localize.Implicit.Addressed.Flow
noncomputable section
open scoped Classical

inductive Frame (n : ℕ) where
  | enter (J : Axes) (Ds : List Table) (U : List (Tag n))
  | loop (j : Fin 3) (J : Axes) (D : Table) (Ds : List Table)
      (t : Tree n) (Q : List (Tag n))
  | gather (j : Fin 3) (J : Axes) (D : Table) (Ds : List Table)
      (a : ℝ) (t : Tree n) (Q rev : List (Tag n))

variable {n b : ℕ}

def Frame.size : Frame n → ℕ
  | .enter _ _ U => U.length + 1
  | .loop _ _ _ _ t Q => 1 + 2 * nodes t + Q.length
  | .gather _ _ _ _ _ t Q rev => 1 + 2 * nodes t + Q.length + rev.length

def load : List (Frame n) → ℕ
  | [] => 0
  | f :: S => f.size + load S

theorem load_cons (f : Frame n) (S : List (Frame n)) :
    load (f :: S) = f.size + load S := rfl

inductive State (n b : ℕ) where
  | run (todo : List (Frame n)) (a : Winner 3) (x : Store b)
  | halt (y : Store b)

def State.size : State n b → ℕ
  | .run S _ _ => load S
  | .halt _ => 0

def State.depth : State n b → ℕ
  | .run S _ _ => S.length
  | .halt _ => 0

/-- Exact controller events, primitive ticks and external traffic. -/
inductive Step {n b : ℕ} (R : Flat.ROM) (p q : Fin n → Space) :
    State n b → State n b → ℕ → ℕ → ℕ → Prop where
  | enter {j J D Ds U S a x} :
      Step R p q (.run (.enter (j :: J) (D :: Ds) U :: S) a x)
        (.run (.loop j J D Ds (start p j (fetch D) U) [] :: S) a x)
        (U.length + nodes (start p j (fetch D) U)) 0 0
  | done {j J D Ds t S a x} (he : peek (fetch D) t = none) :
      Step R p q (.run (.loop j J D Ds t [] :: S) a x) (.run S a x) 1 0 0
  | beginWindow {j J D Ds t} {Q : List (Tag n)} {i S a x}
      (ha : Q.head?.or (peek (fetch D) t) = some i) :
      Step R p q (.run (.loop j J D Ds t Q :: S) a x)
        (.run (.gather j J D Ds (key p j i.1) t Q [] :: S) a x) 1 0 0
  | take {j J D Ds a t Q rev i S z x}
      (he : peek (fetch D) t = some i) (hi : key p j i.1 ≤ a + 4) :
      Step R p q (.run (.gather j J D Ds a t Q rev :: S) z x)
        (.run (.gather j J D Ds a (pop (key p j) (fetch D) t) Q (i :: rev) :: S) z x)
        (visits (key p j) (fetch D) t) 0 0
  | descend {j J D Ds a t} {Q rev : List (Tag n)} {S z x}
      (he : peek (fetch D) t = none ∨ ∃ i, peek (fetch D) t = some i ∧ a + 4 < key p j i.1) :
      Step R p q (.run (.gather j J D Ds a t Q rev :: S) z x)
        (.run (.enter J Ds (Q ++ rev.reverse) ::
          .loop j J D Ds t ((Q ++ rev.reverse).dropWhile
            (fun u => decide (key p j u.1 ≤ a + 2))) :: S) z x)
        ((Q ++ rev.reverse).length + 1) 0 0
  | leaf {U : List (Tag n)} {S a x h j}
      (hu : ∀ u ∈ U, u.2 < n)
      (run : Call (Build.unitROM 1) (displacementRows p q (U.map tip)) x h j) :
      Step R p q (.run (.enter [] [] U :: S) a x)
        (.run S (PlaneCut.best a (decodeWinner (readback h))) h)
        (U.length + 1) j (traffic (displacementRows p q (U.map tip)) h)
  | report {a x y j} (run : Call R (reportIn p q (PlaneCut.best a (0,0))) x y j) :
      Step R p q (.run [] a x) (.halt y) 1 j (traffic (reportIn p q (PlaneCut.best a (0,0))) y)

/-- The two allowances apply at every state, including the final one. -/
inductive Path {n b : ℕ} (R : Flat.ROM) (p q : Fin n → Space) :
    State n b → State n b → ℕ → ℕ → ℕ → ℕ → ℕ → Prop where
  | nil {u : State n b} {s l} (hs : u.size ≤ s) (hl : u.depth ≤ l) :
      Path R p q u u 0 0 0 s l
  | cons {u v w : State n b} {e t d e' t' d' s l}
      (hs : u.size ≤ s) (hl : u.depth ≤ l)
      (step : Step R p q u v e t d) (tail : Path R p q v w e' t' d' s l) :
      Path R p q u w (e + e') (t + t') (d + d') s l

variable {R : Flat.ROM} {p q : Fin n → Space} {u v w : State n b}
  {e t d e' t' d' s l s' l' : ℕ}

theorem Path.single (step : Step R p q u v e t d)
    (hs : u.size ≤ s) (hl : u.depth ≤ l) (hs' : v.size ≤ s) (hl' : v.depth ≤ l) :
    Path R p q u v e t d s l :=
  .cons hs hl step (.nil hs' hl')

theorem Path.join (h : Path R p q u v e t d s l) (k : Path R p q v w e' t' d' s l) :
    Path R p q u w (e + e') (t + t') (d + d') s l := by
  induction h with
  | nil => simpa only [Nat.zero_add] using k
  | cons hs hl step _ ih =>
    simp only [Nat.add_assoc]
    exact .cons hs hl step (ih k)

theorem Path.mono (h : Path R p q u v e t d s l) (hs : s ≤ s') (hl : l ≤ l') :
    Path R p q u v e t d s' l' := by
  induction h with
  | nil hu hv => exact .nil (hu.trans hs) (hv.trans hl)
  | cons hu hv step _ ih => exact .cons (hu.trans hs) (hv.trans hl) step (ih hs hl)

theorem nodes_pop (v : Record n → ℝ) (get : Tag n → ℕ → Option (Tag n)) (t : Tree n) :
    nodes (pop v get t) = nodes t := by
  induction t with
  | leaf s => rcases s with _ | ⟨u,i⟩ <;> rfl
  | branch x l r il ir =>
    rw [pop]
    split <;> simp only [pair,nodes,il,ir]

theorem nodes_pull {v : Record n → ℝ} {get : Tag n → ℕ → Option (Tag n)}
    {a : ℝ} {t L u k} (h : Pull v get a t L u k) : nodes u = nodes t := by
  induction h with
  | done | above => rfl
  | step _ _ _ ih => exact ih.trans (nodes_pop _ _ _)

end
end Lumii.Localize.Implicit.Addressed.Flow
