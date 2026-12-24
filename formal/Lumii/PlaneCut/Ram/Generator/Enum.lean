import Lumii.PlaneCut.Ram.Generator.Each

/-!
Compile an ordered enumeration by substituting the code that consumes
each entry. At a product, the second loop runs inside the first. Its
environment can still read every field of the outer entry. There is
no tape of function values or abstract index lookup.
-/

namespace Lumii.PlaneCut.Ram.Generator
noncomputable section

universe u v w

abbrev View (α : Type u) := ∀ E : Env, (E.Dom → α) → Prop

def Stable {α : Type u} (P : View α) :=
  ∀ {E D : Env} {a : E.Dom → α} {u : D.Dom → E.Dom},
    P E a → Map D E u → P D (fun x => a (u x))

def Lists {α : Type u} (P : View α) (F : List Key → List α) :=
  ∀ (E : Env) (k : E.Dom → α → List Key → Halve.Masks),
    (∀ (D : Env) (u : D.Dom → E.Dom), Map D E u →
      ∀ a : D.Dom → α, P D a → Feasible D (fun x L => k (u x) (a x) L)) →
    Feasible E (fun x L => (F L).flatMap (fun a => k x a L))

variable {α : Type u} {β : Type v} {γ : Type w}
  {P : View α} {Q : View β} {R : View γ}
  {F G : List Key → List α} {H : List Key → List β}

theorem Lists.const (a : α) (h : ∀ E, P E (fun _ => a)) : Lists P (fun _ => [a]) := by
  intro E k hk
  exact (hk E id (.id _) _ (h E)).congr (by intro x L; rw [List.flatMap_singleton]; rfl)

theorem Lists.append (hf : Lists P F) (hg : Lists P G) :
    Lists P (fun L => F L ++ G L) := by
  intro E k hk
  exact ((hf E k hk).append (hg E k hk)).congr (by intros; rw [List.flatMap_append])

theorem Lists.map (hf : Lists P F) (g : α → β)
    (h : ∀ (E : Env) (a : E.Dom → α), P E a → Q E (fun x => g (a x))) :
    Lists Q (fun L => (F L).map g) := by
  intro E k hk
  have hr := hf E (fun x a => k x (g a)) (fun D u hu a ha => hk D u hu _ (h D a ha))
  exact hr.congr (by intro x L; rw [List.flatMap_map])

private theorem product_flat (X : List α) (Y : List β) (g : α → β → γ)
    (k : γ → Halve.Masks) :
    ((X ×ˢ Y).map (fun p => g p.1 p.2)).flatMap k =
      X.flatMap (fun a => Y.flatMap (fun b => k (g a b))) := by
  induction X with
  | nil => simp
  | cons a X ih =>
    simp only [List.product_cons,List.map_append,List.flatMap_append,ih,
      List.flatMap_cons,List.flatMap_map]

theorem Lists.product (hf : Lists P F) (hh : Lists Q H) (hp : Stable P)
    (g : α → β → γ)
    (h : ∀ (E : Env) (a : E.Dom → α) (b : E.Dom → β),
      P E a → Q E b → R E (fun x => g (a x) (b x))) :
    Lists R (fun L => (F L ×ˢ H L).map (fun p => g p.1 p.2)) := by
  intro E k hk
  have hr := hf E (fun x a L => (H L).flatMap fun b => k x (g a b) L) (by
    intro D u hu a ha
    exact hh D (fun x b => k (u x) (g (a x) b)) fun B v hv b hb =>
      hk B _ (hu.comp hv) _ (h B _ b (hp ha hv) hb))
  exact hr.congr (fun x L => (product_flat _ _ g (fun z => k x z L)).symm)

theorem Lists.bindKeys {P' : View Key} (h : ∀ E : Env, P' (push E) (fun x => x.2)) :
    Lists P' (fun L => L) := by
  intro E k hk
  exact Feasible.each (E := E) (hk _ _ (forget E) _ (h E))

end
end Lumii.PlaneCut.Ram.Generator
