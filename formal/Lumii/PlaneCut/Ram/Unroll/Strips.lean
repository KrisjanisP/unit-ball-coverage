import Lumii.PlaneCut.Ram.Unroll.Gap
import Lumii.PlaneCut.Ram.Unroll.Marks
import Lumii.PlaneCut.Ram.Unroll.Sort

/-!
Build strip records by testing candidate endpoints, the midpoint, and all
intervening columns. Compare decoded records lexicographically for emission.
-/

namespace Lumii.PlaneCut.Ram.Unroll

variable {n : ℕ}

namespace Batch

def strips {α : Type} (S : Batch n α) (X : Batch n (Expr n))
    (p : α → Expr n → Expr n) : Batch n (α × Expr n × Expr n) :=
  (S.product (X.product X)).filter fun z =>
    let l := z.2.1
    let r := z.2.2
    (l.strict r).both <| (notE (p z.1 l)).both <| (notE (p z.1 r)).both <|
    (p z.1 ((l.add r).div (.add .one .one))).both <|
    X.all fun x => impliesE ((l.strict x).both (x.strict r)) (p z.1 x)

theorem Rep.strips {α β : Type} {S : Batch n α} {X : Batch n (Expr n)}
    {p : α → Expr n → Expr n} {v : Fin n → ℝ} {d : α → β}
    {T : Finset β} {Y : Finset ℝ} {U : β → Set ℝ}
    (hs : S.Rep v d T) (hx : X.Rep v (fun x => x.val v) Y)
    (hp : ∀ a x, (p a x).yes v ↔ x.val v ∈ U (d a)) :
    (S.strips X p).Rep v (Prod.map d (Prod.map (fun x => x.val v) (fun x => x.val v)))
      (Wall.strips T Y U) := by
  classical
  unfold Batch.strips Wall.strips
  refine (hs.product (hx.product hx)).filter ?_
  intro z
  have hall := hx.all
    (Q := fun x => x ∈ Set.Ioo (z.2.1.val v) (z.2.2.val v) → x ∈ U (d z.1))
    (p := fun x => impliesE ((z.2.1.strict x).both (x.strict z.2.2)) (p z.1 x))
    (fun x => by
      simp only [yes_impliesE, Expr.yes_both, Expr.yes_strict, hp, Set.mem_Ioo])
  simp only [Expr.yes_both, Expr.yes_strict, yes_notE, hall, hp, Prod.map_fst,
    Prod.map_snd, Expr.val, one_add_one_eq_two]

end Batch

namespace Frame

def faces (f : Frame n) (A : Batch n (Site n)) : Batch n ((Bound n × Bound n) × XY n) :=
  let B := f.tokens A
  (B.product B).strips (f.columns A) (f.good B)

theorem Rep.faces {f : Frame n} {v : Fin n → ℝ} {c : Trapezoid}
    {A : Batch n (Site n)} {H : Finset Key} (h : f.Rep v c)
    (ha : A.Rep v (fun k => k.val v) H) :
    (f.faces A).Rep v
      (Prod.map (Prod.map (fun b => b.val v) (fun b => b.val v))
        (Prod.map (fun x => x.val v) (fun x => x.val v))) (Wall.faces c H) := by
  exact ((h.tokens ha).product (h.tokens ha)).strips (h.columns ha) (h.good (h.tokens ha))

end Frame

open Wall

/-- Use both weak comparisons for equality of the first fields. -/
def lexPair {α β : Type} (le : α → α → Expr n) (le' : β → β → Expr n)
    (x y : α × β) : Expr n :=
  (notE (le y.1 x.1)).either (((le x.1 y.1).both (le y.1 x.1)).both (le' x.2 y.2))

theorem yes_lexPair {α β α' β' : Type} [a : Rank α'] [b : Rank β']
    {v : Fin n → ℝ} {d : α → α'} {d' : β → β'}
    {le : α → α → Expr n} {le' : β → β → Expr n}
    (hle : ∀ x y, (le x y).yes v ↔ a.order.le (d x) (d y))
    (hle' : ∀ x y, (le' x y).yes v ↔ b.order.le (d' x) (d' y))
    (x y : α × β) :
    (lexPair le le' x y).yes v ↔
      (Rank.order (α := α' × β')).le (Prod.map d d' x) (Prod.map d d' y) := by
  let : LinearOrder α' := a.order
  let : LinearOrder β' := b.order
  change _ ↔ (toLex (Prod.map d d' x) : α' ×ₗ β') ≤ toLex (Prod.map d d' y)
  simp only [lexPair, Expr.yes_either, yes_notE, Expr.yes_both, hle, hle',
    Prod.Lex.le_iff, ofLex_toLex, Prod.map_fst, Prod.map_snd]
  rw [not_le, ← le_antisymm_iff]

theorem yes_rankReal (v : Fin n → ℝ) (x y : Expr n) :
    (x.weak y).yes v ↔ (Rank.order (α := ℝ)).le (x.val v) (y.val v) :=
  Expr.yes_weak x y v

theorem yes_rankBound (v : Fin n → ℝ) (s t : Bound n) :
    (s.leE t).yes v ↔ (Rank.order (α := Side)).le (s.val v) (t.val v) :=
  Bound.yes_leE s t v

end Lumii.PlaneCut.Ram.Unroll
