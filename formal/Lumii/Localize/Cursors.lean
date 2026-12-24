import Lumii.Localize.Online

/-!
The transient tree stores parent records with offsets, not translated
runs. A real leaf probes one logical address in the shared sibling lists.
Only the specification `expand` materializes the pending runs.
-/

open Lumii.SphereChart
namespace Lumii.Localize.Implicit.Cursor
noncomputable section

variable {n : ℕ} (v : Record n → ℝ) (B : Fin n → Space) (K : Axes) (j : Fin 3)

abbrev Slot (n : ℕ) := Option (Record n × ℕ)

inductive Tree (n : ℕ) where
  | leaf (slot : Slot n)
  | branch (top : Option (Record n)) (left right : Tree n)

def read : Slot n → Option (Record n)
  | none => none
  | some (u,i) => (siblings B K j u.2)[i]?.map (fun t => (u.1,t))

def peek : Tree n → Option (Record n)
  | .leaf s => read B K j s
  | .branch x _ _ => x

theorem peek_leaf (u : Record n) (i : ℕ) :
    peek B K j (.leaf (some (u,i))) =
      (siblings B K j u.2)[i]?.map (fun t => (u.1,t)) := rfl

def pair (l r : Tree n) :=
  let x := peek B K j l
  let y := peek B K j r
  Tree.branch (if Tournament.useLeft v x y then x else y) l r

def pop : Tree n → Tree n
  | .leaf none => .leaf none
  | .leaf (some (u,i)) => .leaf (some (u,i+1))
  | .branch _ l r =>
    if Tournament.useLeft v (peek B K j l) (peek B K j r) then
      pair v B K j (pop l) r
    else pair v B K j l (pop r)

def visits : Tree n → ℕ
  | .leaf _ => 1
  | .branch _ l r =>
    1 + if Tournament.useLeft v (peek B K j l) (peek B K j r) then visits l else visits r

def nodes : Tree n → ℕ
  | .leaf _ => 1
  | .branch _ l r => 1 + nodes l + nodes r

inductive Reads (v : Record n → ℝ) (B : Fin n → Space) (K : Axes) (j : Fin 3) :
    Tree n → List (Record n) → ℕ → Prop where
  | done {t} (he : peek B K j t = none) : Reads v B K j t [] 0
  | step {t i L k} (he : peek B K j t = some i) (hs : Reads v B K j (pop v B K j t) L k) :
    Reads v B K j t (i :: L) (visits v B K j t + k)

def fill : ℕ → List (Record n) → Tree n × List (Record n)
  | 0, [] => (.leaf none, [])
  | 0, u :: U => (.leaf (some (u,0)), U)
  | h + 1, U =>
    let l := fill h U
    let r := fill h l.2
    (pair v B K j l.1 r.1, r.2)

def start (p B : Fin n → Space) (K : Axes) (j : Fin 3) (U : List (Record n)) :=
  (fill (key p j) B K j (Nat.log 2 U.length + 1) U).1

def expand : Tree n → Tournament.Tree (Record n)
  | .leaf none => .leaf []
  | .leaf (some (u,i)) => .leaf ((cursor B K j u).drop i)
  | .branch x l r => .branch x (expand l) (expand r)

theorem peek_expand (t : Tree n) :
    Tournament.peek (expand B K j t) = peek B K j t := by
  cases t with
  | leaf s =>
    cases s with
    | none => rfl
    | some a =>
      rcases a with ⟨u,i⟩
      simp only [expand,Tournament.peek,List.head?_drop,cursor,List.getElem?_map,peek_leaf]
  | branch => rfl

theorem expand_pair (l r : Tree n) :
    expand B K j (pair v B K j l r) =
      Tournament.pair v (expand B K j l) (expand B K j r) := by
  simp only [pair,expand,Tournament.pair,peek_expand]

theorem expand_pop (t : Tree n) :
    expand B K j (pop v B K j t) = Tournament.erase v (expand B K j t) := by
  induction t with
  | leaf s =>
    cases s with
    | none => rfl
    | some a =>
      rcases a with ⟨u,i⟩
      simp only [pop,expand,Tournament.erase,List.tail_drop]
  | branch x l r il ir =>
    simp only [pop,expand,Tournament.erase,peek_expand]
    split <;> simp only [expand_pair,il,ir]

theorem nodes_expand (t : Tree n) :
    Tournament.nodes (expand B K j t) = nodes t := by
  induction t with
  | leaf s => cases s <;> rfl
  | branch x l r il ir => simp only [expand,Tournament.nodes,nodes,il,ir]

theorem visits_expand (t : Tree n) :
    Tournament.visits v (expand B K j t) = visits v B K j t := by
  induction t with
  | leaf s => cases s <;> rfl
  | branch x l r il ir => simp only [expand,Tournament.visits,visits,peek_expand,il,ir]

/-- No validity or sorting assumption: every trace and its visit count
are preserved in both directions. -/
theorem reads_iff (t : Tree n) (L : List (Record n)) (k : ℕ) :
    Reads v B K j t L k ↔ Tournament.Reads v (expand B K j t) L k := by
  induction L generalizing t k with
  | nil =>
    constructor
    · intro h
      cases h with
      | done he => exact .done ((peek_expand B K j t).trans he)
    · intro h
      cases h with
      | done he => exact .done ((peek_expand B K j t).symm.trans he)
  | cons i L ih =>
    constructor
    · intro h
      cases h with
      | step he hs =>
        rw [← visits_expand]
        refine .step ((peek_expand B K j t).trans he) ?_
        rw [← expand_pop]
        exact (ih _ _).mp hs
    · intro h
      cases h with
      | step he hs =>
        rw [visits_expand]
        refine .step ((peek_expand B K j t).symm.trans he) ((ih _ _).mpr ?_)
        rw [expand_pop]
        exact hs

theorem expand_fill (h : ℕ) (U : List (Record n)) :
    let a := fill v B K j h U
    Tournament.fill v h (runs B K j U) = (expand B K j a.1, runs B K j a.2) := by
  induction h generalizing U with
  | zero => cases U <;> rfl
  | succ h ih =>
    simp only [Tournament.fill,fill,ih,expand_pair]

theorem expand_start (p B : Fin n → Space) (K : Axes) (j : Fin 3) (U : List (Record n)) :
    expand B K j (start p B K j U) = setup p B K j U := by
  have hl : (runs B K j U).length = U.length := List.length_map _
  rw [start,setup,Tournament.tree,hl,expand_fill]

inductive Perfect : Tree n → ℕ → Prop where
  | leaf {s} : Perfect (.leaf s) 0
  | branch {x l r h} (hl : Perfect l h) (hr : Perfect r h) :
    Perfect (.branch x l r) (h + 1)

theorem fill_perfect (h : ℕ) (U : List (Record n)) :
    Perfect (fill v B K j h U).1 h := by
  induction h generalizing U with
  | zero => cases U <;> exact .leaf
  | succ h ih =>
    rw [fill]
    exact .branch (ih U) (ih (fill v B K j h U).2)

theorem pop_perfect {t : Tree n} {h : ℕ} (ht : Perfect t h) :
    Perfect (pop v B K j t) h ∧ visits v B K j t = h + 1 := by
  induction ht with
  | @leaf s => cases s <;> exact ⟨.leaf,rfl⟩
  | branch hl hr il ir =>
    rw [pop,visits]
    split
    · exact ⟨.branch il.1 hr,by rw [il.2, Nat.add_comm]⟩
    · exact ⟨.branch hl ir.1,by rw [ir.2, Nat.add_comm]⟩

theorem exact_visits {t : Tree n} {L : List (Record n)} {k h : ℕ}
    (hs : Reads v B K j t L k) (ht : Perfect t h) : k = (h + 1) * L.length := by
  induction hs with
  | done => simp
  | step _ _ ih =>
    obtain ⟨hp,hv⟩ := pop_perfect v B K j ht
    rw [hv,ih hp,List.length_cons,Nat.mul_succ,Nat.add_comm]

private theorem trace_menu {t : Tournament.Tree (Record n)} {L : List (Record n)} {k : ℕ}
    (hs : Tournament.Reads v t L k) (ht : Tournament.Valid v t) :
    L = Tournament.menu v t := by
  induction hs with
  | done he =>
    rw [Tournament.peek_valid v ht] at he
    exact (List.head?_eq_none_iff.mp he).symm
  | step he _ ih =>
    obtain ⟨hp,hm,_⟩ := Tournament.pop v _ ht
    rw [Tournament.peek_valid v ht] at he
    obtain ⟨_,hl⟩ := List.head?_eq_some_iff.mp he
    rw [ih hp,hm,hl,List.tail_cons]

/-- The deque's actual input trace uses the cursor tree with exactly
one root-to-leaf path per record. Size counts only transient tree nodes. -/
theorem stage (p B : Fin n → Space)
    (hg : ∀ i k j, B i j < B k j → B i j + 1 < B k j)
    (K : Axes) (j : Fin 3) (U : List (Record n)) (hu : U.Nodup) :
    let t := start p B K j U
    let M := sequence p B K j U
    let L := (queueScan (key p j) [] M).flatMap Prod.fst
    nodes t ≤ 4 * (U.length + 1) ∧ L = M ∧ M.length = (next B K j U.toFinset).card ∧
      Reads (key p j) B K j t L ((Nat.log 2 U.length + 2) * M.length) := by
  intro t M L
  obtain ⟨hv,_,hn,_,hm,⟨k,hs,_⟩,_⟩ := Implicit.stage p B hg K j U hu
  have he : L = M := trace_menu (key p j) hs hv
  have ht : expand B K j t = setup p B K j U := expand_start p B K j U
  have hr : Reads (key p j) B K j t L k := by
    rw [reads_iff,ht]
    exact hs
  have hk := exact_visits (key p j) B K j hr
    (fill_perfect (key p j) B K j (Nat.log 2 U.length + 1) U)
  rw [he] at hk
  refine ⟨?_,he,hm,?_⟩
  · rw [← nodes_expand B K j,ht]
    exact hn
  · rw [hk] at hr
    exact hr

end
end Lumii.Localize.Implicit.Cursor
