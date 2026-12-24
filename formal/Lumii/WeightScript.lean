import Lumii.PlaneCut.Charges

/-!
The geometry fixes the weight expressions and the order of offers.
Only `offer` compares scores. Neither the incumbent nor the result of an
offer is an input to an expression. Costs exclude geometry construction.
-/

open Lumii.SphereChart Lumii.PlaneCut Lumii.PlanarCandidates

namespace Lumii.WeightScript
noncomputable section

universe u v

inductive Expr (I : Type) where
  | zero
  | var (i : I)
  | add (e e' : Expr I)
  | sub (e e' : Expr I)

namespace Expr

variable {I A : Type}

def eval : Expr I → (I → ℝ) → ℝ
  | .zero, _ => 0
  | .var i, w => w i
  | .add e e', w => e.eval w + e'.eval w
  | .sub e e', w => e.eval w - e'.eval w

def cost : Expr I → ℕ
  | .zero | .var _ => 0
  | .add e e' | .sub e e' => e.cost + e'.cost + 1

def sum (S : Finset A) (f : A → Expr I) : Expr I :=
  S.toList.foldr (fun i e => .add (f i) e) .zero

@[simp] theorem eval_sum (S : Finset A) (f : A → Expr I) (w : I → ℝ) :
    (sum S f).eval w = ∑ i ∈ S, (f i).eval w := by
  unfold sum
  rw [← Finset.sum_map_toList]
  induction S.toList with
  | nil => simp [eval]
  | cons i L ih => simp [eval, ih]

@[simp] theorem cost_sum (S : Finset A) (f : A → Expr I) :
    (sum S f).cost = S.card + ∑ i ∈ S, (f i).cost := by
  unfold sum
  rw [← Finset.sum_map_toList, ← Finset.length_toList]
  induction S.toList with
  | nil => simp [cost]
  | cons i L ih =>
    simp only [List.foldr_cons, cost, ih, List.length_cons, List.map_cons, List.sum_cons]
    omega

end Expr

inductive Code (X : Type u) : Type → Type (max 1 u) where
  | nop {I : Type} : Code X I
  | offer {I : Type} (x : X) : Code X I
  | seq {I : Type} (p q : Code X I) : Code X I
  | bump {I : Type} (d : Expr I) (p : Code X I) : Code X I
  | bank {I J : Type} (S : Finset J) (f : J → Expr I) (p : Code X J) : Code X I

variable {X : Type u}

namespace Code

open scoped Classical in
/-- Sequencing passes only the incumbent. A changed offset or a bank of
precomputed wires is local to the body of the corresponding instruction. -/
def run {I : Type} (p : Code X I) (w : I → ℝ) (b : ℝ) (acc : X × ℝ) : X × ℝ :=
  match p with
  | .nop => acc
  | .offer x => best acc (x, b)
  | .seq p q => run q w b (run p w b acc)
  | .bump d p => run p w (b + d.eval w) acc
  | .bank S f p => run p (fun j => if j ∈ S then (f j).eval w else 0) b acc

def cost {I : Type} (p : Code X I) : ℕ :=
  match p with
  | .nop => 0
  | .offer _ => 1
  | .seq p q => cost p + cost q
  | .bump d p => d.cost + 1 + cost p
  | .bank S f p => S.card + (∑ j ∈ S, (f j).cost) + cost p

variable {I A : Type}

def batch (L : List A) (f : A → Code X I) : Code X I :=
  L.foldr (fun a p => .seq (f a) p) .nop

@[simp] theorem run_batch (L : List A) (f : A → Code X I) (w : I → ℝ) (b : ℝ)
    (acc : X × ℝ) :
    (batch L f).run w b acc = L.foldl (fun r a => (f a).run w b r) acc := by
  unfold batch
  induction L generalizing acc with
  | nil => rfl
  | cons a L ih => simp only [List.foldr_cons, run, ih, List.foldl_cons]

@[simp] theorem cost_batch (L : List A) (f : A → Code X I) :
    (batch L f).cost = (L.map fun a => (f a).cost).sum := by
  unfold batch
  induction L with
  | nil => rfl
  | cons a L ih => simp only [List.foldr_cons, cost, ih, List.map_cons, List.sum_cons]

end Code

theorem best_assoc (p q r : X × ℝ) : best (best p q) r = best p (best q r) := by
  unfold best
  split_ifs <;> first | rfl | order

theorem best_map {Y : Type v} (f : X → Y) (p q : X × ℝ) :
    (f (best p q).1, (best p q).2) = best (f p.1, p.2) (f q.1, q.2) := by
  unfold best
  split <;> simp_all

abbrev Wire := Key × Bool

def pack (w v : Weight) (i : Wire) : ℝ := if i.2 then w i.1 else v i.1

/-- The two closed sides are independent: at equality both wires contribute. -/
def contribExpr (k : Key) (x : Plane) : Expr Wire :=
  .add (if ‖x - k.1‖ ^ 2 ≤ k.2 then .var (k, true) else .zero)
    (if k.2 ≤ ‖x - k.1‖ ^ 2 then .var (k, false) else .zero)

theorem contribExpr_eval (k : Key) (x : Plane) (w v : Weight) :
    (contribExpr k x).eval (pack w v) = contrib w v k x := by
  unfold contribExpr contrib
  split_ifs <;> rfl

theorem contribExpr_cost (k : Key) (x : Plane) : (contribExpr k x).cost = 1 := by
  unfold contribExpr
  split_ifs <;> rfl

def pointExpr (F : Finset Key) (x : Plane) : Expr Wire :=
  Expr.sum F (fun k => contribExpr k x)

theorem pointExpr_eval (F : Finset Key) (x : Plane) (w v : Weight) :
    (pointExpr F x).eval (pack w v) = realScore F w v x := by
  simp only [pointExpr, Expr.eval_sum, contribExpr_eval, contrib, realScore]

theorem pointExpr_cost (F : Finset Key) (x : Plane) :
    (pointExpr F x).cost ≤ 2 * F.card := by
  simp [pointExpr, contribExpr_cost, two_mul]

def delta (e : Edge) (G : Finset Key) (x y : ℝ) : Expr Wire :=
  Expr.sum G fun k => .sub (contribExpr k (e.path y)) (contribExpr k (e.path x))

theorem delta_eval (e : Edge) (G : Finset Key) (x y : ℝ) (w v : Weight) (s : ℝ) :
    s + (delta e G x y).eval (pack w v) = Sweep.adjust (e.values w v) G x y s := by
  simp only [delta, Expr.eval_sum, Expr.eval, contribExpr_eval, Sweep.adjust, Edge.values]

theorem delta_cost (e : Edge) (G : Finset Key) (x y : ℝ) :
    (delta e G x y).cost ≤ 4 * G.card := by
  simp [delta, Expr.cost, contribExpr_cost]
  omega

/-- Both adjustments start from the incoming interval's score. The event
offer does not change the offset passed on to the next interval. -/
def sweep (tag : ℝ → X) (e : Edge) : List (ℝ × Finset Key) → ℝ → Code X Wire
  | [], x => .offer (tag x)
  | (t, G) :: rest, x =>
    let y := Sweep.mid t ((rest.head?.map Prod.fst).getD e.hi)
    .seq (.offer (tag x))
      (.seq (.bump (delta e G x t) (.offer (tag t)))
        (.bump (delta e G x y) (sweep tag e rest y)))

theorem sweep_run (tag : ℝ → X) (e : Edge) (gs : List (ℝ × Finset Key))
    (x : ℝ) (w v : Weight) (s : ℝ) (acc : X × ℝ) :
    (sweep tag e gs x).run (pack w v) s acc =
      let r := Sweep.run (e.values w v) e.hi gs x s
      best acc (tag r.1, r.2) := by
  induction gs generalizing x s acc with
  | nil => rfl
  | cons g gs ih =>
    obtain ⟨t, G⟩ := g
    simp only [sweep, Code.run, delta_eval, ih, Sweep.run, best_map, best_assoc]

theorem sweep_cost (tag : ℝ → X) (e : Edge) (gs : List (ℝ × Finset Key)) (x : ℝ) :
    (sweep tag e gs x).cost ≤ 2 * Sweep.evaluations gs + 4 * gs.length + 1 := by
  induction gs generalizing x with
  | nil => simp [sweep, Code.cost, Sweep.evaluations]
  | cons g gs ih =>
    obtain ⟨t, G⟩ := g
    let y := Sweep.mid t ((gs.head?.map Prod.fst).getD e.hi)
    have ht := delta_cost e G x t
    have hy := delta_cost e G x y
    have hr := ih y
    dsimp only [y] at hy hr
    simp only [sweep, Code.cost, Sweep.evaluations, List.length_cons]
    omega

def feature (tag : Plane → X) (F : Finset Key) (a : Feature) : Code X Wire :=
  match a with
  | .vertex x => .bump (pointExpr F x) (.offer (tag x))
  | .edge e =>
    let gs := Sweep.sortedGroups F e.contacts
    let x := Sweep.mid e.lo ((gs.head?.map Prod.fst).getD e.hi)
    .bump (pointExpr F (e.path x)) (sweep (tag ∘ e.path) e gs x)

theorem feature_run (tag : Plane → X) (F : Finset Key) (a : Feature) (w v : Weight)
    (b : ℝ) (acc : X × ℝ) :
    (feature tag F a).run (pack w v) b acc =
      best acc (tag (a.search F w v b).1, (a.search F w v b).2) := by
  cases a with
  | vertex x => simp only [feature, Code.run, pointExpr_eval, Feature.search]
  | edge e =>
    simp only [feature, Code.run, pointExpr_eval, sweep_run, Feature.search, Edge.search,
      Sweep.start, Sweep.score, Edge.values, contrib, realScore, Function.comp_apply]

theorem feature_cost (tag : Plane → X) (F : Finset Key) (a : Feature) :
    (feature tag F a).cost ≤ 45 * (F.card + 1) := by
  cases a with
  | vertex x =>
    simp only [feature, Code.cost]
    have := pointExpr_cost F x
    omega
  | edge e =>
    let gs := Sweep.sortedGroups F e.contacts
    let x := Sweep.mid e.lo ((gs.head?.map Prod.fst).getD e.hi)
    have hp := pointExpr_cost F (e.path x)
    have hs := sweep_cost (tag ∘ e.path) e gs x
    dsimp only [x, gs] at hp hs
    obtain ⟨he, hn, hl⟩ := Sweep.group_charge e F
    rw [Sweep.evaluations_eq, he] at hs
    simp only [feature, Code.cost]
    omega

end
end Lumii.WeightScript
