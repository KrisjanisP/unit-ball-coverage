import Lumii.Localize.Interleave

/-!
Leaves retain the parent tag and an offset. Winners, queue entries and
emitted records carry child tags. Only the leaf lookup uses the address;
all key comparisons, including ties, use the underlying record.
-/

open Lumii.SphereChart
namespace Lumii.Localize.Implicit.Addressed
noncomputable section

abbrev Tag (n : ℕ) := Record n × ℕ

inductive Tree (n : ℕ) where
  | leaf (slot : Option (Tag n × ℕ))
  | branch (top : Option (Tag n)) (left right : Tree n)

variable {n : ℕ} (v : Record n → ℝ) (get : Tag n → ℕ → Option (Tag n))

def tagTree (src dst : Record n → Tag n) : Cursor.Tree n → Tree n
  | .leaf s => .leaf (s.map fun x => (src x.1,x.2))
  | .branch x l r => .branch (x.map dst) (tagTree src dst l) (tagTree src dst r)

def peek : Tree n → Option (Tag n)
  | .leaf none => none
  | .leaf (some (u,i)) => get u i
  | .branch x _ _ => x

def pair (l r : Tree n) :=
  let x := peek get l
  let y := peek get r
  Tree.branch (if Tournament.useLeft (fun z : Tag n => v z.1) x y then x else y) l r

def pop : Tree n → Tree n
  | .leaf none => .leaf none
  | .leaf (some (u,i)) => .leaf (some (u,i+1))
  | .branch _ l r =>
    if Tournament.useLeft (fun z : Tag n => v z.1) (peek get l) (peek get r) then
      pair v get (pop l) r
    else pair v get l (pop r)

def visits : Tree n → ℕ
  | .leaf _ => 1
  | .branch _ l r =>
    1 + if Tournament.useLeft (fun z : Tag n => v z.1) (peek get l) (peek get r) then
      visits l else visits r

def nodes : Tree n → ℕ
  | .leaf _ => 1
  | .branch _ l r => 1 + nodes l + nodes r

def fill : ℕ → List (Tag n) → Tree n × List (Tag n)
  | 0, [] => (.leaf none, [])
  | 0, u :: U => (.leaf (some (u,0)), U)
  | h + 1, U =>
    let l := fill h U
    let r := fill h l.2
    (pair v get l.1 r.1, r.2)

def start (p : Fin n → Space) (j : Fin 3) (get : Tag n → ℕ → Option (Tag n))
    (U : List (Tag n)) :=
  (fill (key p j) get (Nat.log 2 U.length + 1) U).1

inductive Pull (v : Record n → ℝ) (get : Tag n → ℕ → Option (Tag n))
    (a : ℝ) : Tree n → List (Tag n) → Tree n → ℕ → Prop where
  | done {t} (he : peek get t = none) : Pull v get a t [] t 0
  | above {t i} (he : peek get t = some i) (hi : a < v i.1) : Pull v get a t [] t 0
  | step {t i L u k} (he : peek get t = some i) (hi : v i.1 ≤ a)
      (hs : Pull v get a (pop v get t) L u k) :
      Pull v get a t (i :: L) u (visits v get t + k)

inductive Emit (v : Record n → ℝ) (get : Tag n → ℕ → Option (Tag n)) :
    Tree n → List (Tag n) → List (List (Tag n)) → ℕ → Prop where
  | done {t} (he : peek get t = none) : Emit v get t [] [] 0
  | step {t Q i r u k G l} (ha : Q.head?.or (peek get t) = some i)
      (hf : Pull v get (v i.1 + 4) t r u k)
      (hs : Emit v get u ((Q ++ r).dropWhile (fun x => decide (v x.1 ≤ v i.1 + 2))) G l) :
      Emit v get t Q ((Q ++ r) :: G) (k+l)

theorem tag_nodes (src dst : Record n → Tag n) (t : Cursor.Tree n) :
    nodes (tagTree src dst t) = Cursor.nodes t := by
  induction t with
  | leaf => rfl
  | branch x l r il ir => simp only [tagTree,nodes,Cursor.nodes,il,ir]

variable {B : Fin n → Space} {K : Axes} {j : Fin 3}
  {get : Tag n → ℕ → Option (Tag n)} {src dst : Record n → Tag n}
  (hd : ∀ u, (dst u).1 = u)
  (hr : ∀ u i, get (src u) i = ((cursor B K j u)[i]?).map dst)

include hd in
private theorem tag_useLeft (x y : Option (Record n)) :
    Tournament.useLeft (fun z : Tag n => v z.1) (x.map dst) (y.map dst) =
      Tournament.useLeft v x y := by
  cases x <;> cases y <;> simp only [Option.map_none,Option.map_some,Tournament.useLeft,hd]

include hr in
theorem tag_peek (t : Cursor.Tree n) :
    peek get (tagTree src dst t) = (Cursor.peek B K j t).map dst := by
  cases t with
  | leaf s =>
    rcases s with _ | ⟨u,i⟩
    · rfl
    · rw [Cursor.peek_leaf]
      simpa only [tagTree,Option.map_some,peek,cursor,List.getElem?_map] using hr u i
  | branch => rfl

include hd hr

theorem tag_pair (l r : Cursor.Tree n) :
    tagTree src dst (Cursor.pair v B K j l r) =
      pair v get (tagTree src dst l) (tagTree src dst r) := by
  simp only [Cursor.pair,tagTree,pair,tag_peek hr,tag_useLeft v hd]
  split <;> rfl

theorem tag_pop (t : Cursor.Tree n) :
    tagTree src dst (Cursor.pop v B K j t) = pop v get (tagTree src dst t) := by
  induction t with
  | leaf s => rcases s with _ | ⟨u,i⟩ <;> rfl
  | branch x l r il ir =>
    simp only [Cursor.pop,tagTree,pop,tag_peek hr,tag_useLeft v hd]
    split <;> simp only [tag_pair v hd hr,il,ir]

theorem tag_visits (t : Cursor.Tree n) :
    visits v get (tagTree src dst t) = Cursor.visits v B K j t := by
  induction t with
  | leaf => rfl
  | branch x l r il ir =>
    simp only [tagTree,visits,Cursor.visits,tag_peek hr,tag_useLeft v hd,il,ir]

theorem tag_fill (h : ℕ) (U : List (Record n)) :
    let a := Cursor.fill v B K j h U
    fill v get h (U.map src) = (tagTree src dst a.1, a.2.map src) := by
  induction h generalizing U with
  | zero => cases U <;> rfl
  | succ h ih => simp only [fill,Cursor.fill,ih,tag_pair v hd hr]

theorem tag_start (p : Fin n → Space) (U : List (Record n)) :
    tagTree src dst (Cursor.start p B K j U) = start p j get (U.map src) := by
  rw [Cursor.start,start,List.length_map,tag_fill _ hd hr]

variable {v : Record n → ℝ}

theorem tag_pull {a : ℝ} {t : Cursor.Tree n} {L u k}
    (h : Cursor.Pull v B K j a t L u k) :
    Pull v get a (tagTree src dst t) (L.map dst) (tagTree src dst u) k := by
  induction h with
  | done he => exact .done (by rw [tag_peek hr,he]; rfl)
  | @above t i he hi =>
    exact .above (i := dst i) (by rw [tag_peek hr,he]; rfl) (by rw [hd]; exact hi)
  | step he hi _ ih =>
    rw [List.map_cons,← tag_visits v hd hr]
    rw [tag_pop v hd hr] at ih
    exact .step (by rw [tag_peek hr,he]; rfl) (by rw [hd]; exact hi) ih

theorem tag_emit {t : Cursor.Tree n} {Q G k}
    (h : Cursor.Emit v B K j t Q G k) :
    Emit v get (tagTree src dst t) (Q.map dst) (G.map (List.map dst)) k := by
  induction h with
  | done he => exact .done (by rw [tag_peek hr,he]; rfl)
  | @step t Q i r u k G l ha hf _ ih =>
    rw [List.map_cons,List.map_append]
    refine .step (i := dst i) (u := tagTree src dst u) ?_ ?_ ?_
    · rw [List.head?_map,tag_peek hr,← Option.map_or,ha]
      rfl
    · rw [hd]
      exact tag_pull hd hr hf
    · rw [hd,← List.map_append,List.dropWhile_map]
      simpa only [Function.comp_def,hd] using ih

end
end Lumii.Localize.Implicit.Addressed
