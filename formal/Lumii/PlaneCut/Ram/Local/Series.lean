import Lumii.PlaneCut.Ram.Local.Data

/-!
Preserve the order of finite scans, including products and filters.
The numerical representatives of two different slots may coincide.
-/

namespace Lumii.PlaneCut.Ram.Local
noncomputable section
open Generator Filter

variable {E : Env} {p : Path E} {α β : Type*}
  {P : (E.Dom → α) → Prop} {Q : (E.Dom → β) → Prop}
  {L M : E.Dom → List α} {N : E.Dom → List β}

theorem Series.congr (h : Series p P L) (e : ∀ᶠ x in p.F, L x = M x) :
    Series p P M := by
  obtain ⟨fs,hf,hs⟩ := h
  exact ⟨fs,hf,by filter_upwards [e,hs] with _ he h' using he.symm.trans h'⟩

theorem Series.mono (h : Series p P L) {R : (E.Dom → α) → Prop}
    (hr : ∀ a, P a → R a) : Series p R L := by
  obtain ⟨fs,hf,hs⟩ := h
  exact ⟨fs,fun a ha => hr a (hf a ha),hs⟩

theorem Series.nil (p : Path E) (P : (E.Dom → α) → Prop) :
    Series p P (fun _ => []) := ⟨[],by simp,Eventually.of_forall fun _ => rfl⟩

theorem Series.cons {a : E.Dom → α} (ha : P a) (h : Series p P L) :
    Series p P (fun x => a x :: L x) := by
  obtain ⟨fs,hf,hs⟩ := h
  exact ⟨a::fs,by simpa only [List.forall_mem_cons] using And.intro ha hf,
    hs.mono fun _ e => congrArg (_ :: ·) e⟩

theorem Series.append (h : Series p P L) (g : Series p P M) :
    Series p P (fun x => L x ++ M x) := by
  obtain ⟨fs,hf,hs⟩ := h
  obtain ⟨gs,hg,ht⟩ := g
  refine ⟨fs++gs,fun a ha => (List.mem_append.mp ha).elim (hf a) (hg a),?_⟩
  filter_upwards [hs,ht] with x a b
  rw [a,b,List.map_append]

theorem Series.reverse (h : Series p P L) : Series p P (fun x => (L x).reverse) := by
  obtain ⟨fs,hf,hs⟩ := h
  exact ⟨fs.reverse,by simpa using hf,hs.mono fun x e => by simp only [e,List.map_reverse]⟩

theorem Series.length (h : Series p P L) : Frozen p (fun x => (L x).length) := by
  obtain ⟨fs,_,hs⟩ := h
  exact ⟨fs.length,hs.mono fun x e => by simp only [e,List.length_map]⟩

theorem Series.map (h : Series p P L) (f : E.Dom → α → β)
    (hf : ∀ a, P a → Q (fun x => f x (a x))) :
    Series p Q (fun x => (L x).map (f x)) := by
  obtain ⟨fs,hg,hs⟩ := h
  refine ⟨fs.map (fun a x => f x (a x)),?_,?_⟩
  · intro a ha
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
    exact hf b (hg b hb)
  · filter_upwards [hs] with x e
    simp only [e,List.map_map,Function.comp_def]

theorem Series.flatMap (h : Series p P L) (f : E.Dom → α → List β)
    (hf : ∀ a, P a → Series p Q (fun x => f x (a x))) :
    Series p Q (fun x => (L x).flatMap (f x)) := by
  obtain ⟨fs,hg,hs⟩ := h
  suffices ht : Series p Q (fun x => (fs.map (fun g => g x)).flatMap (f x)) from
    ht.congr (hs.mono fun x e => by rw [e])
  clear hs
  induction fs with
  | nil => exact .nil ..
  | cons a fs ih =>
    rw [List.forall_mem_cons] at hg
    exact (hf a hg.1).append (ih hg.2)

theorem Series.product (h : Series p P L) (g : Series p Q N) :
    Series p (Both P Q) (fun x => L x ×ˢ N x) := by
  have hr := h.flatMap (Q := Both P Q) (fun x a => (N x).map (Prod.mk a))
    (fun a ha => g.map (fun x => Prod.mk (a x)) (by intro b hb; exact ⟨ha,hb⟩))
  apply hr.congr
  refine Eventually.of_forall fun x => ?_
  induction L x with
  | nil => rfl
  | cons a l ih => rw [List.product_cons,List.flatMap_cons,ih]

theorem Series.filter (h : Series p P L) (f : E.Dom → α → Bool)
    (hf : ∀ a, P a → Frozen p (fun x => f x (a x))) :
    Series p P (fun x => (L x).filter (f x)) := by
  obtain ⟨fs,hg,hs⟩ := h
  suffices ht : Series p P (fun x => (fs.map (fun g => g x)).filter (f x)) from
    ht.congr (hs.mono fun x e => by rw [e])
  clear hs
  induction fs with
  | nil => exact .nil ..
  | cons a fs ih =>
    rw [List.forall_mem_cons] at hg
    obtain ⟨b,hb⟩ := hf a hg.1
    cases b
    · exact (ih hg.2).congr (hb.mono fun x hx => by simp [hx])
    · exact (Series.cons hg.1 (ih hg.2)).congr (hb.mono fun x hx => by simp [hx])

theorem Series.foldl (h : Series p P L) (f : E.Dom → β → α → β)
    (hf : ∀ b a, Q b → P a → Q (fun x => f x (b x) (a x))) {u} (hu : Q u)
    (he : ∀ b c, Q b → (∀ᶠ x in p.F, b x = c x) → Q c) :
    Q (fun x => (L x).foldl (f x) (u x)) := by
  obtain ⟨fs,hg,hs⟩ := h
  refine he (fun x => (fs.map (fun g => g x)).foldl (f x) (u x)) _ ?_
    (hs.mono fun x e => by rw [e])
  clear hs
  induction fs generalizing u with
  | nil => exact hu
  | cons a fs ih =>
    rw [List.forall_mem_cons] at hg
    exact ih (hf _ _ hu hg.1) hg.2

theorem Series.toFinset [DecidableEq α] (h : Series p P L) :
    Bunch p P (fun x => (L x).toFinset) :=
  ⟨L,h,Eventually.of_forall fun _ _ => List.mem_toFinset⟩

theorem Series.sum {R : E.Dom → List ℝ} (h : Series p (Number p) R) :
    Number p (fun x => (R x).sum) := by
  obtain ⟨fs,hg,hs⟩ := h
  refine Number.congr (f := fun x => (fs.map (fun g => g x)).sum) ?_
    (hs.mono fun x e => by rw [e])
  clear hs
  induction fs with
  | nil => exact Number.zero p
  | cons a fs ih =>
    rw [List.forall_mem_cons] at hg
    simp only [List.map_cons,List.sum_cons]
    exact hg.1.add (ih hg.2)

theorem Series.ofFn {n : ℕ} (a : E.Dom → Fin n → α) (h : ∀ i, P (fun x => a x i)) :
    Series p P (fun x => List.ofFn (a x)) := by
  refine ⟨List.ofFn (fun i x => a x i),?_,Eventually.of_forall fun x => ?_⟩
  · intro b hb
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hb
    exact h i
  · rw [List.map_ofFn]; rfl

theorem Series.expressions {R : E.Dom → List ℝ} (h : Series p (Number p) R) :
    ∃ es : List (Expr E.n), ∀ᶠ x in p.F, es.map (fun e => e.val (E.read x)) = R x := by
  obtain ⟨fs,hg,hs⟩ := h
  suffices ∃ es : List (Expr E.n), ∀ᶠ x in p.F,
      es.map (fun e => e.val (E.read x)) = fs.map (fun g => g x) by
    obtain ⟨es,he⟩ := this
    exact ⟨es,by filter_upwards [he,hs] with _ a b using a.trans b.symm⟩
  clear hs
  induction fs with
  | nil => exact ⟨[],Eventually.of_forall fun _ => rfl⟩
  | cons a fs ih =>
    rw [List.forall_mem_cons] at hg
    obtain ⟨e,he⟩ := hg.1
    obtain ⟨es,hes⟩ := ih hg.2
    refine ⟨e::es,?_⟩
    filter_upwards [he,hes] with x ha hb
    simp only [List.map_cons,ha,hb]

end
end Lumii.PlaneCut.Ram.Local
