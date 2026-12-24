import Lumii.Localize.SortStable
import Lumii.Driver.Build.Stream
import Lumii.Driver.Build.Arithmetic
import Lumii.PlaneCut.Ram.TapeSort

/-!
Use the six-word tape sorter for arbitrary fixed-width rows. A `Chunk`
retains the original row count on the driver tape; each of its `entries`
is one record on the sorter's tape. The layouts agree word for word.
-/

open Lumii.Driver Lumii.Driver.Build Lumii.PlaneCut.Ram
namespace Lumii.Localize.SortRows

variable {A B C : Type} [Pack A] [Pack B] [Pack C]

structure Chunk (B : Type) where
  key : ℝ
  payload : B

def record (e : ℝ × ℝ) (j : Fin 6) : ℝ :=
  if j = 0 then e.1 else if j = 1 then e.2 else 0

instance : Pack (Chunk B) where
  width := width B * 6
  fields c k :=
    let p := finProdFinEquiv.symm k
    record (c.key, fields c.payload p.1) p.2

def entries (c : Chunk B) : List (ℝ × ℝ) :=
  List.ofFn (fun j => (c.key, fields c.payload j))

theorem entries_length (L : List (Chunk B)) :
    (L.flatMap entries).length = width B * L.length := by
  induction L with
  | nil => simp
  | cons c L ih =>
    rw [List.flatMap_cons, List.length_append, ih, entries, List.length_ofFn,
      List.length_cons, Nat.mul_succ, Nat.add_comm]

theorem entries_order (L : List (Chunk B)) :
    ordered Prod.fst (L.flatMap entries) = (ordered Chunk.key L).flatMap entries := by
  apply ordered_flatMap
  intro c e he
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp he
  rfl

private theorem field_entry (c : Chunk B) (i : Fin (width B)) (j : Fin 6) :
    fields c (finProdFinEquiv (i,j)) = record (c.key, fields c.payload i) j := by
  change record (_, fields c.payload (finProdFinEquiv.symm (finProdFinEquiv (i,j))).1)
    (finProdFinEquiv.symm (finProdFinEquiv (i,j))).2 = _
  rw [Equiv.symm_apply_apply]

private theorem words_chunk (c : Chunk B) : words c = flatten record (entries c) := by
  change List.ofFn (show Fin (width B * 6) → ℝ from fields c) = _
  rw [List.ofFn_mul, flatten, entries, List.flatMap_def, List.map_ofFn]
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext i
  simp only [Function.comp_apply]
  apply congrArg List.ofFn
  funext j
  convert field_entry c i j using 2
  apply Fin.ext
  change i.val * 6 + j.val = j.val + 6 * i.val
  omega

theorem rows_entries (L : List (Chunk B)) :
    rows L = flatten record (L.flatMap entries) := by
  rw [rows, flatten, List.flatMap_assoc]
  exact congrArg (fun f => L.flatMap f) (funext words_chunk)

theorem compare_entries :
    TapeSort.Computes TapeSort.eventCmp record (fun e f => decide (e.1 ≤ f.1)) := by
  intro x y
  simp only [TapeSort.eventCmp, Expr.yes_weak, Expr.val, decide_eq_true_eq]
  rfl

def encode (u : Net B ℝ) : Net B (Chunk B) :=
  ⟨fun k =>
    let p := finProdFinEquiv.symm (show Fin (width B * 6) from k)
    if p.2 = 0 then u.get else if p.2 = 1 then .load p.1 else .zero⟩

def decode (B : Type) [Pack B] : Net (Chunk B) B :=
  ⟨fun i => .load (finProdFinEquiv (i, (1 : Fin 6)))⟩

noncomputable def decorate (u : Net B ℝ) (b : B) : Chunk B :=
  ⟨u.get.val (fields b), b⟩

theorem encode_rep (u : Net B ℝ) : (encode u).Rep id (decorate u) := by
  intro k b
  obtain ⟨⟨i,j⟩, rfl⟩ := finProdFinEquiv.surjective (show Fin (width B * 6) from k)
  rw [field_entry]
  simp only [encode, Equiv.symm_apply_apply, record]
  split
  · rfl
  · split <;> rfl

theorem decode_rep (B : Type) [Pack B] : (decode B).Rep id Chunk.payload := by
  intro i c
  change fields c (finProdFinEquiv (i, (1 : Fin 6))) = _
  rw [field_entry]
  rfl

private def mapStep (A : Type) [Pack A] (u : Net B C) : Net (A × Unit × B) (C × Unit) :=
  (((Net.refl (A × Unit × B)).snd.snd).trans u).pair (Net.unit _)

def mapCode (A : Type) [Pack A] (u : Net B C) : Part := (mapStep A u).remap

theorem map_run (A : Type) [Pack A] {u : Net B C} {f : B → C} (h : u.Rep id f) :
    ∃ c : ℕ, ∀ (L : List B) (a : A) (s : List ℝ),
      (mapCode A u).Runs (frame a L s) (frame a (L.map f) s)
        (c * (L.length+1)) (c * (L.length+1) + s.length) := by
  have hr := Build.remap (X := A × List B) (I := fun _ => B) (u := mapStep A u)
    (a := Prod.fst) (p := fun _ _ => ()) (b := fun _ => id)
    (c := fun _ => f) (d := fun _ _ => ()) Prod.snd
    (by
      let v := fun t : Σ _ : A × List B, B => (t.1.1, (), t.2)
      have hf := h.pull (fun t : Σ _ : A × List B, B => t.2)
      exact ((Net.Rep.refl v).snd.snd.trans hf).pair (Net.Rep.unit v))
  rw [saved_unit, saved_unit] at hr
  obtain ⟨c,hc⟩ := hr
  refine ⟨c,fun L a s => ?_⟩
  simpa only [layout, tape, len, List.map_id, pow_one, mapCode] using hc (a,L) s

end Lumii.Localize.SortRows
