import Lumii.Localize.SortCodec

/-!
Compile stable sorting by a scalar net. The driver counts rows; the inner
sort counts their fields. Preserve the row count below the sorter's two
control words, so even zero-width packs require no special case.
-/

open Lumii.Driver Lumii.Driver.Build Lumii.PlaneCut.Ram
namespace Lumii.Localize
namespace SortRows

variable {A B : Type} [Pack A] [Pack B]

def counts (A : Type) [Pack A] (q : ℕ) : Net (ℝ × A) (ℝ × ℝ × ℝ × A) :=
  let t := Net.refl (ℝ × A)
  (Net.sum (fun _ : Fin q => t.fst)).pair ((Net.zero _).pair t)

private theorem counts_run (A B : Type) [Pack A] [Pack B] :
    ∃ c : ℕ, ∀ (L : List (Chunk B)) (a : A) (s : List ℝ),
      (counts A (width B)).header.Runs (frame a L s)
        (TapeSort.stack (((width B * L.length : ℕ) : ℝ) :: 0 :: (L.length : ℝ) ::
          (words a ++ s)) (rows L) [] [])
        (c * (L.length+1)) (c * (L.length+1) + s.length) := by
  let input := fun x : A × List (Chunk B) => ((x.2.length : ℝ), x.1)
  have i := Net.Rep.refl input
  have sum := Net.Rep.sum (g := fun _ : Fin (width B) => (Net.refl (ℝ × A)).fst)
    (f := fun x _ => (input x).1) (fun _ => i.fst)
  have h : (counts A (width B)).Rep input
      (fun x => (((width B * x.2.length : ℕ) : ℝ), (0 : ℝ), input x)) := by
    refine (sum.pair ((Net.Rep.zero input).pair i)).congr ?_
    intro x
    simp [input]
  obtain ⟨c,hc⟩ := h.header Prod.snd 1
  refine ⟨c,fun L a s => ?_⟩
  simpa only [input, frame, TapeSort.stack, words_prod, words_real, List.cons_append,
    List.nil_append, len, pow_one] using hc (a,L) s

private theorem bill_bound (q n : ℕ) :
    TapeSort.bill (q*n) + 1 ≤ (20*q*(Nat.clog 2 q+1)+2)*((n+1)*(Nat.clog 2 n+1)) := by
  have hl : Nat.clog 2 (q*n) ≤ Nat.clog 2 q + Nat.clog 2 n := by
    apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
    rw [pow_add]
    exact Nat.mul_le_mul (Nat.le_pow_clog (by decide : 1 < 2) q)
      (Nat.le_pow_clog (by decide : 1 < 2) n)
  have h : Nat.clog 2 (q*n)+1 ≤ (Nat.clog 2 q+1)*(Nat.clog 2 n+1) := by
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_succ]
    omega
  unfold TapeSort.bill
  rw [Nat.add_assoc _ 1 1, Nat.add_mul (20*q*(Nat.clog 2 q+1))]
  refine Nat.add_le_add ?_ (Nat.le_mul_of_pos_right 2 (Nat.mul_pos (Nat.succ_pos _)
    (Nat.succ_pos _)))
  calc
    _ ≤ 20*(q*(n+1))*((Nat.clog 2 q+1)*(Nat.clog 2 n+1)) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.le_succ n))) h
    _ = _ := by ring

theorem chunks_run (A B : Type) [Pack A] [Pack B] :
    ∃ c : ℕ, ∀ (L : List (Chunk B)) (a : A) (s : List ℝ),
      ((counts A (width B)).header.seq (TapeSort.part TapeSort.eventCmp)).Runs
        (frame a L s) (frame a (ordered Chunk.key L) s)
        (c * ((L.length+1)*(Nat.clog 2 L.length+1))) (c * (L.length+1) + s.length) := by
  obtain ⟨h,hh⟩ := counts_run A B
  let p := (TapeSort.part TapeSort.eventCmp).size
  let t := p * (20 * width B * (Nat.clog 2 (width B)+1) + 2)
  let w := 28 + 10 * width B + width A + p
  refine ⟨h+t+w,fun L a s => ?_⟩
  have run := TapeSort.sort_run compare_entries (L.flatMap entries)
    ((L.length:ℝ) :: (words a ++ s)) [] [] []
  change (TapeSort.part TapeSort.eventCmp).Runs _
    (TapeSort.stack _ (flatten record (ordered Prod.fst (L.flatMap entries)) ++ []) [] []) _ _ at run
  rw [entries_order, List.append_nil, List.append_nil, ← rows_entries, ← rows_entries,
    entries_length] at run
  have he : (ordered Chunk.key L).length = L.length := List.length_mergeSort _
  unfold frame
  rw [he]
  refine ((hh L a s).join run).mono ?_ ?_
  · have hb := Nat.mul_le_mul_left p (bill_bound (width B) L.length)
    rw [← Nat.mul_assoc p] at hb
    have ha := Nat.mul_le_mul_left h
      (Nat.le_mul_of_pos_right (L.length+1) (Nat.succ_pos (Nat.clog 2 L.length)))
    rw [Nat.add_mul (h+t), Nat.add_mul h]
    exact (Nat.add_le_add ha hb).trans (Nat.le_add_right _ _)
  · simp only [List.length_cons, List.length_append, words_length, List.length_nil]
    rw [Nat.add_mul (h+t), Nat.add_mul h, Nat.mul_succ w]
    have hw : 10 * (width B * L.length) ≤ w * L.length := by
      rw [← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (by unfold w; omega)
    change max _ (27 + 10 * (width B * L.length) + _ + 0 + 0 + 0 + p) ≤ _
    have : 28 + width A + p ≤ w := by unfold w; omega
    omega

theorem ordered_decorate {I : Type} {u : Net B ℝ} {b : I → B} {v : I → ℝ}
    (hu : u.Rep b v) (L : List I) :
    ordered Chunk.key ((L.map b).map (decorate u)) = ((ordered v L).map b).map (decorate u) := by
  rw [List.map_map, List.map_map, ordered, ordered]
  symm
  apply List.map_mergeSort
  intro i _ j _
  simp only [Function.comp_apply, decorate, Net.Rep.scalar.mp hu]

end SortRows
open SortRows

def sortCode (A : Type) [Pack A] {B : Type} [Pack B] (u : Net B ℝ) : Part :=
  (mapCode A (encode u)).seq
    (((counts A (width B)).header.seq (TapeSort.part TapeSort.eventCmp)).seq (mapCode A (decode B)))

theorem sort_run (A : Type) [Pack A] {B : Type} [Pack B] (u : Net B ℝ) :
    ∃ C : ℕ, ∀ {I : Type} (b : I → B) (v : I → ℝ), u.Rep b v →
      ∀ (L : List I) (a : A) (s : List ℝ),
        (sortCode A u).Runs (frame a (L.map b) s) (frame a ((ordered v L).map b) s)
          (C*((L.length+1)*(Nat.clog 2 L.length+1))) (C*(L.length+1)+s.length) := by
  obtain ⟨c,hc⟩ := map_run A (encode_rep u)
  obtain ⟨d,hd⟩ := chunks_run A B
  obtain ⟨e,he⟩ := map_run A (decode_rep B)
  refine ⟨c+(d+e),fun {I} b v hu L a s => ?_⟩
  have pre := hc (L.map b) a s
  have mid := hd ((L.map b).map (decorate u)) a s
  rw [ordered_decorate hu] at mid
  have post := he (((ordered v L).map b).map (decorate u)) a s
  have run := pre.join (mid.join post)
  have hlen : (ordered v L).length = L.length := List.length_mergeSort _
  have hmap : (((ordered v L).map b).map (decorate u)).map Chunk.payload =
      (ordered v L).map b := by
    rw [List.map_map]
    exact List.map_id _
  simp only [hmap, List.length_map, hlen] at run
  refine run.mono ?_ ?_
  · have h := Nat.le_mul_of_pos_right (L.length+1) (Nat.succ_pos (Nat.clog 2 L.length))
    rw [Nat.add_mul c, Nat.add_mul d]
    exact Nat.add_le_add (Nat.mul_le_mul_left c h)
      (Nat.add_le_add_left (Nat.mul_le_mul_left e h) _)
  · rw [Nat.add_mul c, Nat.add_mul d]
    omega

end Lumii.Localize
