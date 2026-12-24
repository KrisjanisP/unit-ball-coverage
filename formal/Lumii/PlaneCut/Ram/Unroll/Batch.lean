import Lumii.PlaneCut.Ram.Scalar

/-!
Guarded lists for unrolling finite searches. The list fixes the shape of the
expression tree before the input is known. Only the semantics discard inactive
entries and identify duplicates after decoding.
-/

namespace Lumii.PlaneCut.Ram.Unroll

structure Batch (n : ℕ) (α : Type) where
  entries : List (Expr n × α)

namespace Batch
variable {n : ℕ} {α β γ δ : Type}

def plain (L : List α) : Batch n α :=
  ⟨L.map fun a => (.one, a)⟩

def single (a : α) : Batch n α := plain [a]

def union (A B : Batch n α) : Batch n α :=
  ⟨A.entries ++ B.entries⟩

def image (A : Batch n α) (f : α → β) : Batch n β :=
  ⟨A.entries.map fun z => (z.1, f z.2)⟩

def filter (A : Batch n α) (p : α → Expr n) : Batch n α :=
  ⟨A.entries.map fun z => (z.1.both (p z.2), z.2)⟩

def biUnion (A : Batch n α) (f : α → Batch n β) : Batch n β :=
  ⟨A.entries.flatMap fun z =>
    (f z.2).entries.map fun w => (z.1.both w.1, w.2)⟩

def product (A : Batch n α) (B : Batch n β) : Batch n (α × β) :=
  A.biUnion fun a => B.image fun b => (a, b)

def ex (A : Batch n α) (p : α → Expr n) : Expr n :=
  Expr.any A.entries fun z => z.1.both (p z.2)

def all (A : Batch n α) (p : α → Expr n) : Expr n :=
  (A.ex fun a => (p a).strict .one).strict .one

def Rep (A : Batch n α) (v : Fin n → ℝ) (d : α → β) (S : Finset β) : Prop :=
  ∀ b, b ∈ S ↔ ∃ z ∈ A.entries, z.1.yes v ∧ d z.2 = b

private theorem exists_map (L : List α) (f : α → β) (P : β → Prop) :
    (∃ b ∈ L.map f, P b) ↔ ∃ a ∈ L, P (f a) := by
  constructor
  · rintro ⟨b, hb, h⟩
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb
    exact ⟨a, ha, h⟩
  · rintro ⟨a, ha, h⟩
    exact ⟨_, List.mem_map.mpr ⟨a, ha, rfl⟩, h⟩

theorem rep_plain [DecidableEq β] (L : List α) (v : Fin n → ℝ) (d : α → β) :
    (plain L).Rep v d (L.map d).toFinset := by
  intro b
  rw [List.mem_toFinset, List.mem_map]
  simp only [plain, exists_map, Expr.yes, Expr.val, le_refl, true_and]

theorem rep_single (a : α) (v : Fin n → ℝ) (d : α → β) :
    (single a).Rep v d {d a} := by
  classical
  simpa [single] using rep_plain [a] v d

variable {A : Batch n α} {v : Fin n → ℝ} {d : α → β} {S : Finset β}
  {d' : γ → δ} {T : Finset δ}

private theorem exists_rep (h : A.Rep v d S) (Q : β → Prop) :
    (∃ b ∈ S, Q b) ↔ ∃ z ∈ A.entries, z.1.yes v ∧ Q (d z.2) := by
  constructor
  · rintro ⟨b, hb, hQ⟩
    obtain ⟨z, hz, hg, rfl⟩ := (h b).mp hb
    exact ⟨z, hz, hg, hQ⟩
  · rintro ⟨z, hz, hg, hQ⟩
    exact ⟨_, (h _).mpr ⟨z, hz, hg, rfl⟩, hQ⟩

theorem Rep.union [DecidableEq β] {B : Batch n α} {U : Finset β}
    (h : A.Rep v d S) (k : B.Rep v d U) :
    (A.union B).Rep v d (S ∪ U) := by
  intro b
  simp only [Finset.mem_union, h b, k b, Batch.union, List.mem_append, or_and_right, exists_or]

theorem Rep.image [DecidableEq δ] {f : α → γ} {g : β → δ}
    (h : A.Rep v d S) (hf : ∀ a, d' (f a) = g (d a)) :
    (A.image f).Rep v d' (S.image g) := by
  intro b
  rw [Finset.mem_image, exists_rep h]
  simp only [Batch.image, exists_map, hf]

theorem Rep.filter {p : α → Expr n} {Q : β → Prop} [DecidablePred Q]
    (h : A.Rep v d S) (hp : ∀ a, (p a).yes v ↔ Q (d a)) :
    (A.filter p).Rep v d (S.filter Q) := by
  intro b
  rw [Finset.mem_filter, h b]
  simp only [Batch.filter, exists_map, Expr.yes_both, hp]
  constructor
  · rintro ⟨⟨z, hz, hg, rfl⟩, hQ⟩
    exact ⟨z, hz, ⟨hg, hQ⟩, rfl⟩
  · rintro ⟨z, hz, ⟨hg, hQ⟩, rfl⟩
    exact ⟨⟨z, hz, hg, rfl⟩, hQ⟩

theorem Rep.biUnion [DecidableEq δ] {f : α → Batch n γ} {g : β → Finset δ}
    (h : A.Rep v d S) (hf : ∀ a, (f a).Rep v d' (g (d a))) :
    (A.biUnion f).Rep v d' (S.biUnion g) := by
  intro b
  rw [Finset.mem_biUnion, exists_rep h]
  constructor
  · rintro ⟨z, hz, hg, hb⟩
    obtain ⟨w, hw, hwg, hd⟩ := (hf z.2 b).mp hb
    exact ⟨_, List.mem_flatMap.mpr ⟨z, hz, List.mem_map.mpr ⟨w, hw, rfl⟩⟩,
      (Expr.yes_both ..).mpr ⟨hg, hwg⟩, hd⟩
  · rintro ⟨u, hu, hug, hd⟩
    obtain ⟨z, hz, hu⟩ := List.mem_flatMap.mp hu
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hu
    obtain ⟨hg, hwg⟩ := (Expr.yes_both ..).mp hug
    exact ⟨z, hz, hg, (hf z.2 b).mpr ⟨w, hw, hwg, hd⟩⟩

theorem Rep.product {B : Batch n γ} (h : A.Rep v d S) (k : B.Rep v d' T) :
    (A.product B).Rep v (Prod.map d d') (S ×ˢ T) := by
  classical
  rw [Batch.product, Finset.product_eq_biUnion]
  apply h.biUnion
  intro a
  exact k.image (fun _ => rfl)

theorem Rep.ex {p : α → Expr n} {Q : β → Prop}
    (h : A.Rep v d S) (hp : ∀ a, (p a).yes v ↔ Q (d a)) :
    (A.ex p).yes v ↔ ∃ b ∈ S, Q b := by
  simp only [Batch.ex, Expr.yes_any, Expr.yes_both, hp, exists_rep h]

private theorem yes_not (p : Expr n) (v : Fin n → ℝ) :
    (p.strict .one).yes v ↔ ¬ p.yes v := by
  rw [Expr.yes_strict, Expr.val, ← not_le]
  rfl

theorem Rep.all {p : α → Expr n} {Q : β → Prop}
    (h : A.Rep v d S) (hp : ∀ a, (p a).yes v ↔ Q (d a)) :
    (A.all p).yes v ↔ ∀ b ∈ S, Q b := by
  have hn : ∀ a, ((p a).strict .one).yes v ↔ ¬ Q (d a) := by
    intro a
    rw [yes_not, hp]
  rw [Batch.all, yes_not, h.ex (Q := fun b => ¬ Q b) hn]
  simp

end Batch
end Lumii.PlaneCut.Ram.Unroll
