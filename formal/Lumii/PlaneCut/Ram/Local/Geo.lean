import Lumii.PlaneCut.Ram.Local.Data
import Lumii.PlaneCut.Wall.Rank
import Lumii.PlaneCut.Wall.Gap

/-!
The coordinates of local sites and bounds determine their equality,
lexicographic order, and the tests for open-band membership.
-/

open Lumii.SphereChart

namespace Lumii.PlaneCut.Ram.Local
noncomputable section
open Generator Filter

variable {E : Env} {p : Path E}

theorem Same.both {α β : Type*} {P : (E.Dom → α) → Prop} {Q : (E.Dom → β) → Prop}
    (hP : Same p P) (hQ : Same p Q) : Same p (Both P Q) := by
  intro a b ha hb
  exact ((hP ha.1 hb.1).and (hQ ha.2 hb.2)).congr
    (Eventually.of_forall fun _ => Prod.ext_iff.symm)

theorem Number.same (p : Path E) : Same p (Number p) :=
  fun _ _ => Number.eq

theorem Site.same (p : Path E) : Same p (Site p) := by
  have h : Same p (Point p) := by
    intro a b ha hb
    refine (((ha 0).eq (hb 0)).and ((ha 1).eq (hb 1))).congr
      (Eventually.of_forall fun x => ?_)
    constructor
    · rintro ⟨h₀,h₁⟩
      ext i
      fin_cases i
      · exact h₀
      · exact h₁
    · intro he
      rw [he]
      exact ⟨rfl,rfl⟩
  exact h.both (Number.same p)

private theorem lexLe {α : Type*} [LE α] {a b : E.Dom → ℝ} {c d : E.Dom → α}
    (ha : Number p a) (hb : Number p b) (h : Settled p (fun x => c x ≤ d x)) :
    Settled p (fun x => toLex (a x,c x) ≤ toLex (b x,d x)) :=
  ((ha.lt hb).or ((ha.eq hb).and h)).congr
    (Eventually.of_forall fun x =>
      (Prod.Lex.le_iff (x := toLex (a x,c x)) (y := toLex (b x,d x))).symm)

theorem Site.le {a b} (ha : Site p a) (hb : Site p b) :
    Settled p (fun x => Listing.keyTuple (a x) ≤ Listing.keyTuple (b x)) :=
  lexLe (ha.1 0) (hb.1 0) (lexLe (ha.1 1) (hb.1 1) (ha.2.le hb.2))

theorem Bound.flat {y} (h : Number p y) : Bound p (fun x => Side.flat (y x)) :=
  Or.inl ⟨y,h,Eventually.of_forall fun _ => rfl⟩

theorem Bound.arc {a u} (ha : Site p a) (hu : Frozen p u) :
    Bound p (fun x => Side.arc (a x) (u x)) := by
  obtain ⟨v,hv⟩ := hu
  exact Or.inr ⟨a,v,ha,hv.mono fun _ he => congrArg (Side.arc _) he⟩

theorem Bound.same (p : Path E) : Same p (Bound p) := by
  intro a b ha hb
  rcases ha with ⟨y,hy,he⟩ | ⟨k,u,hk,he⟩ <;>
    rcases hb with ⟨z,hz,hf⟩ | ⟨l,v,hl,hf⟩
  · exact (hy.eq hz).congr (by filter_upwards [he,hf] with x h j; simp [h,j])
  · exact Or.inr (by filter_upwards [he,hf] with x h j; simp [h,j])
  · exact Or.inr (by filter_upwards [he,hf] with x h j; simp [h,j])
  · exact ((Site.same p hk hl).and (Settled.const p (u = v))).congr (by
      filter_upwards [he,hf] with x h j
      simp [h,j])

private theorem arcRank (p : Path E) (u : Bool) :
    Number p (fun _ => if u then 1 else 2) := by
  cases u
  · exact Number.two p
  · exact Number.one p

theorem Bound.le {a b} (ha : Bound p a) (hb : Bound p b) :
    Settled p (fun x => Wall.sideTuple (a x) ≤ Wall.sideTuple (b x)) := by
  rcases ha with ⟨y,hy,he⟩ | ⟨k,u,hk,he⟩ <;>
    rcases hb with ⟨z,hz,hf⟩ | ⟨l,v,hl,hf⟩
  · exact (hy.le hz).congr (by
      filter_upwards [he,hf] with x h j
      simp [h,j,Wall.sideTuple,Prod.Lex.le_iff,← le_iff_lt_or_eq])
  · exact Or.inl (by
      filter_upwards [he,hf] with x h j
      cases v <;> norm_num [h,j,Wall.sideTuple,Prod.Lex.le_iff])
  · exact Or.inr (by
      filter_upwards [he,hf] with x h j
      cases u <;> norm_num [h,j,Wall.sideTuple,Prod.Lex.le_iff])
  · exact (lexLe (arcRank p u) (arcRank p v) (hk.le hl)).congr (by
      filter_upwards [he,hf] with x h j
      simp only [h,j,Wall.sideTuple])

private theorem siteRad {k t} (hk : Site p k) (ht : Number p t) :
    Number p (fun x => (k x).2 - (t x - (k x).1 0)^2) :=
  hk.2.sub ((ht.sub (hk.1 0)).pow 2)

private theorem arcSign (p : Path E) (u : Bool) :
    Number p (fun _ => if u then 1 else -1) := by
  cases u
  · simpa using (Number.zero p).sub (Number.one p)
  · exact Number.one p

theorem Bound.height {a t} (ha : Bound p a) (ht : Number p t) :
    Number p (fun x => (a x).height (t x)) := by
  rcases ha with ⟨y,hy,he⟩ | ⟨k,u,hk,he⟩
  · exact hy.congr (he.mono fun _ hx => by rw [hx,Side.height])
  · exact ((hk.1 1).add ((arcSign p u).mul (siteRad hk ht).sqrt)).congr (by
      filter_upwards [he] with x hx
      simp [hx,Side.height,arcPath,point])

theorem Bound.rad {a t} (ha : Bound p a) (ht : Number p t) :
    Number p (fun x => Wall.rad (a x) (t x)) := by
  rcases ha with ⟨y,hy,he⟩ | ⟨k,u,hk,he⟩
  · exact (Number.one p).congr (he.mono fun _ hx => by rw [hx,Wall.rad])
  · exact (siteRad hk ht).congr (he.mono fun _ hx => by rw [hx,Wall.rad])

theorem Region.lower {c t} (h : Region p c) (ht : Number p t) :
    Number p (fun x => (c x).band.lower (t x)) :=
  (h.bottom.height ht).congr (Eventually.of_forall fun x => by rw [(c x).lower])

theorem Region.upper {c t} (h : Region p c) (ht : Number p t) :
    Number p (fun x => (c x).band.upper (t x)) :=
  (h.top.height ht).congr (Eventually.of_forall fun x => by rw [(c x).upper])

theorem Region.mem {c v} (h : Region p c) (hv : Point p v) :
    Settled p (fun x => v x ∈ (c x).band.region) :=
  (h.lo.lt (hv 0)).and (((hv 0).lt h.hi).and
    (((h.lower (hv 0)).lt (hv 1)).and ((hv 1).lt (h.upper (hv 0)))))

end
end Lumii.PlaneCut.Ram.Local
