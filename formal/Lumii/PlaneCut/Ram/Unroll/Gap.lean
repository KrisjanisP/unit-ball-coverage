import Lumii.PlaneCut.Ram.Unroll.Batch
import Lumii.PlaneCut.Ram.Unroll.Words
import Lumii.PlaneCut.Wall.Fibre

/-!
Column predicates on symbolic bounds. Guarded batches supply both token
membership and the quantifiers over tokens, without inspecting real inputs.
-/

namespace Lumii.PlaneCut.Ram.Unroll

variable {n : ℕ}

private def tokenE (B : Batch n (Bound n)) (s : Bound n) : Expr n :=
  B.ex fun t => t.eqE s

private def clearE (g : Bound n × Bound n) (s : Bound n) (x : Expr n) : Expr n :=
  impliesE (notE (s.eqE g.1)) (impliesE (notE (s.eqE g.2))
    (impliesE (Expr.zero.weak (s.rad x))
      (((s.height x).strict (g.1.height x)).either ((g.2.height x).strict (s.height x)))))

namespace Frame

def good (f : Frame n) (B : Batch n (Bound n)) (g : Bound n × Bound n)
    (x : Expr n) : Expr n :=
  (tokenE B g.1).both <| (tokenE B g.2).both <|
    (f.lo.strict x).both <| (x.strict f.hi).both <|
    (Expr.zero.strict (g.1.rad x)).both <| (Expr.zero.strict (g.2.rad x)).both <|
    ((g.1.height x).strict (g.2.height x)).both <|
    ((g.1.eqE f.bottom).either ((f.bottom.height x).strict (g.1.height x))).both <|
    ((g.2.eqE f.top).either ((g.2.height x).strict (f.top.height x))).both <|
    B.all fun s => clearE g s x

def atHeight (f : Frame n) (B : Batch n (Bound n)) (x : Expr n) (s : Bound n) : Expr n :=
  (tokenE B s).both <| (Expr.zero.weak (s.rad x)).both <|
    ((f.bottom.height x).weak (s.height x)).both ((s.height x).weak (f.top.height x))

def inner (f : Frame n) (B : Batch n (Bound n)) (s : Bound n) (x : Expr n) : Expr n :=
  (tokenE B s).both <| ((f.lo.strict x).both (x.strict f.hi)).both <|
    (Expr.zero.weak (s.rad x)).both <|
    ((f.bottom.height x).strict (s.height x)).both ((s.height x).strict (f.top.height x))

def lone (_f : Frame n) (B : Batch n (Bound n)) (x : Expr n) (s : Bound n) : Expr n :=
  B.all fun t => impliesE (Expr.zero.weak (t.rad x))
    (impliesE (eqE (s.height x) (t.height x)) (s.eqE t))

def levels (f : Frame n) (B : Batch n (Bound n)) (x : Expr n) : Batch n (Expr n) :=
  (B.filter (f.atHeight B x)).image fun s => s.height x

def blocked (f : Frame n) (B : Batch n (Bound n)) (x : Expr n)
    (p : Expr n × Expr n) : Expr n :=
  notE <| (B.product B).ex fun g => (f.good B g x).both <|
    (eqE (g.1.height x) p.1).both (eqE (g.2.height x) p.2)

variable {f : Frame n} {B : Batch n (Bound n)} {v : Fin n → ℝ}
  {c : Trapezoid} {H : Finset Key}

private theorem yes_tokenE
    (hb : B.Rep v (fun b => b.val v) (Wall.tokens c H)) (s : Bound n) :
    (tokenE B s).yes v ↔ s.val v ∈ Wall.tokens c H := by
  rw [tokenE, Batch.Rep.ex (p := fun t => t.eqE s) (Q := fun t => t = s.val v) hb
    (fun t => Bound.yes_eqE t s v)]
  simp

private theorem yes_clearE (g : Bound n × Bound n) (s : Bound n) (x : Expr n) :
    (clearE g s x).yes v ↔ Wall.clear (g.1.val v, g.2.val v) (s.val v) (x.val v) := by
  simp only [clearE, yes_impliesE, yes_notE, Bound.yes_eqE, Expr.yes_weak,
    Expr.yes_either, Expr.yes_strict, Expr.val, Bound.val_rad, Bound.val_height, Wall.clear]

theorem Rep.good (h : f.Rep v c)
    (hb : B.Rep v (fun b => b.val v) (Wall.tokens c H)) (g : Bound n × Bound n)
    (x : Expr n) :
    (f.good B g x).yes v ↔ Wall.Good c H (g.1.val v, g.2.val v) (x.val v) := by
  have he := Batch.Rep.all (p := fun s => clearE g s x)
    (Q := fun s => Wall.clear (g.1.val v, g.2.val v) s (x.val v)) hb
    (fun s => yes_clearE (v := v) g s x)
  simp only [Frame.good, Expr.yes_both, yes_tokenE hb, Expr.yes_strict, Expr.yes_either,
    Bound.yes_eqE, Bound.val_rad, Bound.val_height, Expr.val, h.lo, h.hi, h.bottom, h.top,
    ← c.lower, ← c.upper, he]
  constructor
  · rintro ⟨hl, hr, hxl, hxu, hlo, hhi, hlt, hlb, hub, hc⟩
    exact ⟨hl, hr, ⟨hxl, hxu⟩, hlo, hhi, hlt, hlb, hub, hc⟩
  · intro hg
    exact ⟨hg.left, hg.right, hg.within.1, hg.within.2, hg.lo, hg.hi, hg.between,
      hg.lower, hg.upper, hg.empty⟩

theorem Rep.atHeight (h : f.Rep v c)
    (hb : B.Rep v (fun b => b.val v) (Wall.tokens c H)) (x : Expr n) (s : Bound n) :
    (f.atHeight B x s).yes v ↔ Wall.AtHeight c H (x.val v) (s.val v) := by
  simp only [Frame.atHeight, Expr.yes_both, yes_tokenE hb, Expr.yes_weak, Expr.val,
    Bound.val_rad, Bound.val_height, h.bottom, h.top, ← c.lower, ← c.upper]
  exact ⟨fun ⟨ht, ha, hl, hu⟩ => ⟨ht, ha, hl, hu⟩,
    fun hs => ⟨hs.token, hs.active, hs.lower, hs.upper⟩⟩

theorem Rep.inner (h : f.Rep v c)
    (hb : B.Rep v (fun b => b.val v) (Wall.tokens c H)) (s : Bound n) (x : Expr n) :
    (f.inner B s x).yes v ↔ Wall.inside c H (s.val v) (x.val v) := by
  simp only [Frame.inner, Expr.yes_both, yes_tokenE hb, Expr.yes_strict, Expr.yes_weak,
    Expr.val, Bound.val_rad, Bound.val_height, h.lo, h.hi, h.bottom, h.top,
    ← c.lower, ← c.upper, Wall.inside, Set.mem_Ioo]

theorem Rep.lone (_h : f.Rep v c)
    (hb : B.Rep v (fun b => b.val v) (Wall.tokens c H)) (x : Expr n) (s : Bound n) :
    (f.lone B x s).yes v ↔ Wall.lone c H (x.val v) (s.val v) := by
  unfold Frame.lone Wall.lone
  apply Batch.Rep.all (Q := fun t =>
    0 ≤ Wall.rad t (x.val v) → (s.val v).height (x.val v) = t.height (x.val v) → s.val v = t) hb
  intro t
  simp only [yes_impliesE, Expr.yes_weak, Expr.val, Bound.val_rad, yes_eqE, Bound.val_height,
    Bound.yes_eqE]

theorem Rep.levels (h : f.Rep v c)
    (hb : B.Rep v (fun b => b.val v) (Wall.tokens c H)) (x : Expr n) :
    (f.levels B x).Rep v (fun y => y.val v) (Wall.levels c H (x.val v)) := by
  classical
  unfold Frame.levels Wall.levels
  exact Batch.Rep.image (d' := fun y => y.val v) (f := fun s => s.height x)
    (g := fun s => s.height (x.val v))
    (Batch.Rep.filter (p := f.atHeight B x) (Q := Wall.AtHeight c H (x.val v)) hb
      (h.atHeight hb x))
    (fun s => Bound.val_height s x v)

theorem Rep.blocked (h : f.Rep v c)
    (hb : B.Rep v (fun b => b.val v) (Wall.tokens c H)) (x : Expr n)
    (p : Expr n × Expr n) :
    (f.blocked B x p).yes v ↔ Wall.blocked c H (x.val v) (p.1.val v, p.2.val v) := by
  rw [Frame.blocked, yes_notE, Wall.blocked]
  apply not_congr
  apply Batch.Rep.ex (Q := fun g : Wall.Gap => Wall.Good c H g (x.val v) ∧
      g.1.height (x.val v) = p.1.val v ∧ g.2.height (x.val v) = p.2.val v)
    (Batch.Rep.product (B := B) (d' := fun b => b.val v) (T := Wall.tokens c H) hb hb)
  intro g
  simp only [Expr.yes_both, h.good hb, yes_eqE, Bound.val_height, Prod.map]

end Frame
end Lumii.PlaneCut.Ram.Unroll
