import Lumii.Driver.Pack
import Lumii.PlaneCut.Ram.Part.Transfer

/-!
Compile a circuit on four fixed-width records into one prefix rule.
Gather the field projections before evaluating them, so the load indices
are independent of the input.
-/

namespace Lumii.Driver
noncomputable section
open Lumii.PlaneCut.Ram Lumii.PlaneCut.Ram.Rewrite

variable {X A B C D E F G H : Type}
  [Pack A] [Pack B] [Pack C] [Pack D] [Pack E] [Pack F] [Pack G] [Pack H]

def ports (a : A) (b : B) (c : C) (d : D) : Stacks :=
  ⟨words a,words b,words c,words d⟩

@[simp] theorem ports_size (a : A) (b : B) (c : C) (d : D) :
    (ports a b c d).size = width A + width B + width C + width D := by
  simp only [ports,Quad.size,words_length]

private def projections (a : X → A) := List.ofFn (fun j x => fields (a x) j)

private theorem load_fields {n : ℕ} {u : X → Stacks} {w : List (X → ℝ)}
    (hl : w.length = n) (he : ∀ x, w.map (fun f => f x) = (u x).collect)
    {a : X → A} (ha : projections a ⊆ w) :
    Circuit (fun x => (WithLp.toLp 2 ((u x).inputs n) : Reduction.Vec n)) a := by
  intro j
  obtain ⟨i,hi,hf⟩ := List.getElem_of_mem (ha (List.mem_ofFn.mpr ⟨j,rfl⟩))
  refine ⟨.load ⟨i,hl ▸ hi⟩,fun x => ?_⟩
  change ((u x).collect[i]?).getD 0 = fields (a x) j
  rw [← he,List.getElem?_map,List.getElem?_eq_getElem hi,hf]
  rfl

private theorem send_fields {a : X → A} {b : X → B} (h : Circuit a b) :
    ∃ l : List (Expr (width A)), ∀ x, l.map (fun e => e.val (fields (a x))) = words (b x) := by
  choose f hf using h
  refine ⟨List.ofFn f,fun x => ?_⟩
  rw [List.map_ofFn]
  exact congrArg List.ofFn (funext fun j => hf j x)

variable {a : X → A} {b : X → B} {c : X → C} {d : X → D}
  {e : X → E} {f : X → F} {g : X → G} {h : X → H}

theorem ports_rule
    (hc : Circuit (fun x => (a x,b x,c x,d x)) (fun x => (e x,f x,g x,h x))) :
    ∃ r : Rule Unit, (∀ x, r.matchesInput (ports (a x) (b x) (c x) (d x))) ∧
      (∀ x, r.eval (ports (a x) (b x) (c x) (d x)) = ((),ports (e x) (f x) (g x) (h x))) := by
  let n := width A + width B + width C + width D
  let u := fun x => ports (a x) (b x) (c x) (d x)
  let w := (projections d).reverse ++ (projections c).reverse ++
    (projections a).reverse ++ projections b
  have hl : w.length = n := by
    simp only [w,projections,List.length_append,List.length_reverse,List.length_ofFn,n]
    omega
  have he : ∀ x, w.map (fun f => f x) = (u x).collect := by
    intro x
    simp only [w,projections,List.map_append,List.map_reverse,List.map_ofFn,List.append_assoc,
      u,ports,Quad.collect,words,Function.comp_def]
  have ha := load_fields hl he (a := a) (by intro t ht; simp [w,ht])
  have hb := load_fields hl he (a := b) (by intro t ht; simp [w,ht])
  have hc' := load_fields hl he (a := c) (by intro t ht; simp [w,ht])
  have hd := load_fields hl he (a := d) (by intro t ht; simp [w,ht])
  have out := (ha.pair (hb.pair (hc'.pair hd))).trans hc
  obtain ⟨le,he⟩ := send_fields out.fst
  obtain ⟨lf,hf⟩ := send_fields out.snd.fst
  obtain ⟨lg,hg⟩ := send_fields out.snd.snd.fst
  obtain ⟨lh,hh⟩ := send_fields out.snd.snd.snd
  refine ⟨⟨width A,width B,width C,width D,.send () ⟨le,lf,lg,lh⟩⟩,?_,?_⟩
  · intro x
    exact ⟨words_length _,words_length _,words_length _,words_length _⟩
  · intro x
    simp only [Rule.eval,Tree.eval,Quad.map,ports]
    congr 2
    · exact he x
    · exact hf x
    · exact hg x
    · exact hh x

theorem ports_run
    (hc : Circuit (fun x => (a x,b x,c x,d x)) (fun x => (e x,f x,g x,h x))) :
    ∃ p : Part, ∀ x s, p.Runs ((ports (a x) (b x) (c x) (d x)).join s)
      ((ports (e x) (f x) (g x) (h x)).join s) p.size
      (20 + ((ports (a x) (b x) (c x) (d x)).join s).size + p.size) := by
  obtain ⟨r,hm,he⟩ := ports_rule hc
  exact ⟨Part.line r,fun x s => Part.line_run r _ _ s (hm x) (he x)⟩

end
end Lumii.Driver
