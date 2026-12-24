import Lumii.Localize.ROM
import Lumii.Localize.Radius
import Lumii.Driver.Consensus

/-!
Prescribed translation votes, with a common positive tolerance. Read
the matrix once and keep the tolerance for the change back to the
original units. There is no isometry assumption on the supplied matrix.
-/

open Lumii.Driver Lumii.Driver.Build Lumii.Driver.Consensus Lumii.SphereChart
open Lumii.PlaneCut.Ram Lumii.PlaneCut.Ram.Rewrite
open Lumii.Driver.Addressed Lumii.Driver.Addressed.Primitive
namespace Lumii.Localize

variable {n : ℕ}

private abbrev Header := Matrix3 × ℝ
private abbrev Row := Space × Space × ℝ

private def applyNet {A : Type} [Pack A] (R : Net A Matrix3) (p : Net A Space) : Net A Space :=
  Net.vec ![R.fst.inner p,R.snd.fst.inner p,R.snd.snd.inner p]

private theorem apply_rep {A X : Type} [Pack A] {a : X → A} {R : X → Matrix3} {p : X → Space}
    {u : Net A Matrix3} {v : Net A Space} (hu : u.Rep a R) (hv : v.Rep a p) :
    (applyNet u v).Rep a (fun x => act (R x) (p x)) := by
  apply Net.Rep.vec
  intro i
  fin_cases i
  · exact hu.fst.inner hv
  · exact hu.snd.fst.inner hv
  · exact hu.snd.snd.inner hv

private def normalized : Net (Header × Row) (Space × ℝ) :=
  let i := Net.refl (Header × Row)
  let v := i.snd.snd.fst.vsub (applyNet i.fst.fst i.snd.fst)
  (i.fst.snd.inv.smul v).pair i.snd.snd.snd

def translationRows : Part :=
  normalized.convert.seq (Net.refl Header).snd.compute.part

private structure Case where
  n : ℕ
  R : Matrix3
  r : ℝ
  p : Fin n → Space
  q : Fin n → Space
  w : Fin n → ℝ

theorem translation_rows :
    ∃ C : ℕ, ∀ (n : ℕ) (R : Matrix3) (r : ℝ) (p q : Fin n → Space) (w : Fin n → ℝ),
      translationRows.Runs (start (R,r) (fun i => (p i,q i,w i)))
        (start r (fun i => (scaled (vote R p q) r i,w i))) (C*(n+1)) (C*(n+1)) := by
  let a (x : Case) := (x.R,x.r)
  let b (x : Case) (i : Fin x.n) := (x.p i,x.q i,x.w i)
  let c (x : Case) (i : Fin x.n) := (scaled (vote x.R x.p x.q) x.r i,x.w i)
  let view := fun t : Σ x : Case, Fin x.n => (a t.1,b t.1 t.2)
  have i := Net.Rep.refl view
  have v := i.snd.snd.fst.vsub (apply_rep i.fst.fst i.snd.fst)
  have pre := Build.convert (u := normalized) (n := Case.n) (a := a) (b := b) (c := c)
    ((i.fst.snd.inv.smul v).pair i.snd.snd.snd)
  have keep := (Net.Rep.refl a).snd.compute (tape (order Case.n) c) 1
  obtain ⟨C,h⟩ := pre.seq (keep.executes.congr (by simp [len,order]) (fun _ _ => rfl)
    (fun _ _ => rfl))
  refine ⟨C,fun n R r p q w => ?_⟩
  simpa only [translationRows,layout,frame,start,order,tape,List.length_map,List.length_finRange,
    List.append_nil,a,b,c,pow_one,List.length_nil,Nat.add_zero] using h ⟨n,R,r,p,q,w⟩ []

private def rescale : Net (Space × ℝ × ℝ) (Space × ℝ) :=
  let i := Net.refl (Space × ℝ × ℝ)
  (i.snd.snd.smul i.fst).pair i.snd.fst

theorem translation_return :
    ∃ c : ℕ, ∀ (t : Space) (v r : ℝ) (L : List ℝ),
      rescale.header.Runs ⟨words (t,v,r),L,[],[]⟩ ⟨words (r • t,v),L,[],[]⟩
        (c*(L.length+1)) (c*(L.length+1)) := by
  let view := fun x : (Space × ℝ × ℝ) × List ℝ => x.1
  have i := Net.Rep.refl view
  obtain ⟨c,h⟩ := ((i.snd.snd.smul i.fst).pair i.snd.fst).header Prod.snd 1
  refine ⟨c,fun t v r L => ?_⟩
  have hrows : rows L = L := by
    induction L with
    | nil => rfl
    | cons x xs ih =>
      change words x ++ rows xs = x :: xs
      rw [ih,words_real]
      rfl
  simpa [len,view,hrows,rescale] using h ((t,v,r),L) []

set_option compiler.extract_closed false in
@[noinline] def translationProgram (_ : Unit) : Scan.Machine :=
  close ((translationRows.seq (call (weightedProgram 1))).seq rescale.header)

set_option compiler.extract_closed false in
@[noinline] def translationROM (_ : Unit) : Flat.ROM :=
  Flat.flatten (Primitive.compile (translationProgram ()))

theorem translation_score (R : Matrix3) {r : ℝ} (hr : 0 < r) (p q : Fin n → Space)
    (w : Fin n → ℝ) (t : Space) :
    weight (scaled (vote R p q) r) w (r⁻¹ • t) = score R p q (fun _ => r) w t ∧
    covered (scaled (vote R p q) r) (r⁻¹ • t) = inliers R p q (fun _ => r) t := by
  constructor
  · simp only [weight,scaled,scaled_dist hr,Consensus.residual,score]
  · unfold covered inliers
    congr 1
    funext i
    simp only [scaled,scaled_dist hr,Consensus.residual]

theorem translation_run :
    ∃ C : ℕ, 0 < C ∧ ∀ (n : ℕ) (R : Matrix3) (r : ℝ) (p q : Fin n → Space)
      (w : Fin n → ℝ), 0 < r → (∀ i, 0 ≤ w i) →
      let z := result 1 (scaled (vote R p q) r) w (List.finRange n)
      let t := r • z.1
      let m := (feasibleAt (vote R p q) r).card
      z.2 = score R p q (fun _ => r) w t ∧ (∀ y, score R p q (fun _ => r) w y ≤ z.2) ∧
        RunsOn (translationProgram ()) (start (R,r) (fun i => (p i,q i,w i)))
          (finish t z.2 (inliers R p q (fun _ => r) t))
          (C*(sorting n + m)) (C*(n+1)) := by
  obtain ⟨A,hA⟩ := translation_rows
  obtain ⟨B,_,hB⟩ := weighted_run 1
  obtain ⟨K,hK⟩ := translation_return
  refine ⟨A+B+K+32,by omega,?_⟩
  intro n R r p q w hr hw z t m
  let V := scaled (vote R p q) r
  obtain ⟨he,hopt,hrun⟩ := hB n V w hw
  have hz := translation_score R hr p q w (r • z.1)
  rw [inv_smul_smul₀ hr.ne'] at hz
  refine ⟨he.trans hz.1,fun y => (translation_score R hr p q w y).1.ge.trans (hopt _),?_⟩
  have first := hA n R r p q w
  have mid := hrun.relocate [r]
  let L := (covered V z.1).map (fun i => (i.val:ℝ))
  have last := hK z.1 z.2 r L
  have hL : L.length ≤ n := by
    rw [show L.length = (covered V z.1).length from List.length_map _]
    exact (List.length_filter_le _ _).trans_eq List.length_finRange
  have hL' : L.length + 1 ≤ n + 1 := Nat.succ_le_succ hL
  have heq : count V = m := scaled_count _ hr
  rw [heq] at mid
  change RunsOn _ _ (finish (r • z.1) z.2 (inliers R p q (fun _ => r) (r • z.1))) _ _
  rw [← hz.2]
  simp only [start,finish,words_prod,words_unit,words_real,words_vec,
    List.nil_append,List.cons_append,List.append_assoc,List.length_cons,List.length_nil] at first mid last ⊢
  apply close_run
  refine ((first.join mid).join last).mono ?_ ?_
  · have hs := (sorting_linear n).trans (Nat.le_add_right _ m)
    have ha := Nat.mul_le_mul_left A hs
    have hk := Nat.mul_le_mul_left K (hL'.trans hs)
    simp only [Nat.add_mul]
    omega
  · have hk := Nat.mul_le_mul_left K hL'
    simp only [Nat.add_mul]
    omega

theorem translation_rom :
    ∃ C : ℕ, 0 < C ∧ ∀ (n : ℕ) (R : Matrix3) (r : ℝ) (p q : Fin n → Space)
      (w : Fin n → ℝ), 0 < r → (∀ i, 0 ≤ w i) →
      ∃ t : Space, (∀ y, score R p q (fun _ => r) w y ≤ score R p q (fun _ => r) w t) ∧
        Flat.Runs (translationROM ()) (start (R,r) (fun i => (p i,q i,w i)))
          (finish t (score R p q (fun _ => r) w t) (inliers R p q (fun _ => r) t))
          (23*(C*(sorting n + (feasibleAt (vote R p q) r).card))) (C*(n+1)) := by
  obtain ⟨C,hC,h⟩ := translation_run
  refine ⟨C,hC,fun n R r p q w hr hw => ?_⟩
  obtain ⟨he,hopt,run⟩ := h n R r p q w hr hw
  rw [he] at run
  exact ⟨_,fun y => (hopt y).trans he.le,Flat.compiled run⟩

end Lumii.Localize
