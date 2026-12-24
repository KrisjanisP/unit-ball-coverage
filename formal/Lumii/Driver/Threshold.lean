import Lumii.Driver.Encoding
import Lumii.Driver.Composition

/-!
Save a copy of the input length below a call. At return, replace the
centre and score by the excess over that length and a threshold flag.
The left tape is unchanged by this last fixed-size operation.
-/

open Lumii.PlaneCut.Ram Lumii.PlaneCut.Ram.Scan Lumii.PlaneCut.Ram.Rewrite
open Lumii.Reduction

namespace Lumii.Driver
noncomputable section

theorem RunsOn.mono {M : Machine} {x y : Stacks} {t b t' b' : ℕ}
    (h : RunsOn M x y t b) (ht : t ≤ t') (hb : b ≤ b') : RunsOn M x y t' b' := by
  obtain ⟨⟨j,hj,he⟩,hw⟩ := h
  exact ⟨⟨j,hj.trans ht,he⟩,fun i => (hw i).trans hb⟩

private theorem endpoints {M : Machine} {x y : Stacks} {t b : ℕ}
    (h : RunsOn M x y t b) : 20 + x.size ≤ b ∧ 20 + y.size ≤ b := by
  obtain ⟨⟨_,hj,he⟩,hw⟩ := h
  obtain ⟨v,hv⟩ := he t hj
  have h₀ := hw 0
  have h₁ := hw t
  rw [Function.iterate_zero_apply,Quad.width] at h₀
  rw [hv,Quad.width] at h₁
  exact ⟨h₀,h₁⟩

private theorem headerPart {A B X : Type} [Pack A] [Pack B] {a : X → A} {b : X → B}
    (h : Circuit a b) :
    ∃ p : Part, ∀ x L, p.Runs ⟨words (a x),L,[],[]⟩ ⟨words (b x),L,[],[]⟩ p.size
      (20 + Quad.size (⟨words (a x),L,[],[]⟩ : Stacks) + p.size) := by
  have i := Circuit.refl (fun x => (a x,(),(),()))
  obtain ⟨p,hp⟩ := ports_run ((i.fst.trans h).pair i.snd)
  refine ⟨p,fun x L => ?_⟩
  simpa only [ports,Quad.join,words_unit,List.append_nil,List.nil_append]
    using hp x ⟨[],L,[],[]⟩

def excess (D : ℕ) (n v : ℝ) : ℝ × Bool :=
  (v-n,decide (((D+1 : ℕ):ℝ) ≤ v-n))

theorem threshold (D : ℕ) (X : Type) [Pack X] (P : Machine) :
    ∃ (M : Machine) (C : ℕ), ∀ (n v : ℝ) (x : X) (A B : List ℝ) (t b : ℕ),
      RunsOn P ⟨[n],A,[],[]⟩ ⟨words (x,v),B,[],[]⟩ t b →
      RunsOn M ⟨[n],A,[],[]⟩ ⟨words (excess D n v),B,[],[]⟩ (t+C) (b+C) := by
  have i := Circuit.refl (fun n : ℝ => n)
  obtain ⟨p,hp⟩ := headerPart (i.pair i)
  let view := fun u : X × ℝ × ℝ => u
  have j := Circuit.refl view
  have h := j.snd.fst.sub j.snd.snd
  have hc : Circuit view (fun u => excess D u.2.2 u.2.1) :=
    h.pair (((Circuit.natConst view (D+1)).le h).decide)
  obtain ⟨q,hq⟩ := headerPart hc
  refine ⟨close ((p.seq (call P)).seq q),p.size+q.size+32,fun n v x A B t b run => ?_⟩
  obtain ⟨hs,he⟩ := endpoints run
  have first := hp n A
  have mid := run.relocate [n]
  have last := hq (x,v,n) B
  simp only [view,words_prod,words_real,List.append_assoc,List.cons_append,
    List.nil_append,List.length_cons,List.length_nil] at first mid last
  apply close_run
  refine ((first.join mid).join last).mono (by omega) ?_
  simp only [Quad.size,words_prod,words_real,List.length_append,
    List.length_cons,List.length_nil] at hs he ⊢
  omega

end
end Lumii.Driver
