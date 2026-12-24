import Lumii.PlaneCut.Ram.Scan.Row

/-!
The scan consumes only numerical fields. It works even before grouping:
the output specification is `classify` for an arbitrary row list. Empty
input follows both loop exits without reading a row.
-/

namespace Lumii.PlaneCut.Ram.Scan
noncomputable section
open Input Direct Device Control

variable {M : Machine} {a : ℕ} (c : Cell) (v : Fin 5 → ℝ)

theorem Wired.read_all (h : Wired M a) (L : List Row) (e : ℝ) (A P : List ℝ) :
    let q := Block.classify c.expand L
    ∃ w, Trip M.step Store.width (loop a c v e (flatten rowWords L) A P)
      (mem (a+5282) (regs c w) [e+q.2] [] ((flatten rowWords q.1).reverse ++ A) P)
      (5278*L.length+1) (76+5*L.length+A.length+P.length) := by
  induction L generalizing v e A with
  | nil =>
    have hf : M.Fits (a+1) ([.pop 0 (a+5282)] ++ (fetch a).tail) := h.read
    have he := hf.left.single (loop a c v e [] A P) rfl
    simp only [Block.classify,add_zero,List.length_nil,mul_zero,zero_add]
    refine ⟨v,(M.trip_of_eq (i := 1) he).mono le_rfl ?_⟩
    simp only [loop,mem_width,List.length_cons,List.length_nil]; omega
  | cons r L ih =>
    obtain ⟨w,hr⟩ := h.row c r v e (flatten rowWords L) A P
    simp only [Block.classify,List.length_cons]
    by_cases hk : Conflict.check c.expand r.key = true
    · rw [ite_eq_left hk] at hr ⊢
      obtain ⟨t,ht⟩ := ih w e ((words r).reverse ++ A)
      refine ⟨t,?_⟩
      have he (B : List Row) : flatten rowWords (r::B) = words r ++ flatten rowWords B := rfl
      simp only [he,List.reverse_append,List.append_assoc]
      apply (hr.join ht).mono
      · omega
      · rw [List.length_append,List.length_reverse,words_length,flatten_length]; omega
    · rw [ite_eq_right hk] at hr ⊢
      obtain ⟨t,ht⟩ := ih w (e+r.pay c.expand.band.probe) A
      refine ⟨t,?_⟩
      dsimp only
      rw [← add_assoc e]
      apply (hr.join ht).mono
      · omega
      · rw [flatten_length]; omega

/-- This theorem also applies within larger programs at any base address. -/
theorem scan_trip (h : M.Fits a (code a)) (L : List Row) (P : List ℝ) :
    let q := Block.classify c.expand L
    ∃ w, Trip M.step Store.width
      (mem a (regs c v) [] (flatten rowWords L) [] P)
      (mem (a+5285) (regs c w) [q.2] (flatten rowWords q.1) [] P)
      (5293*L.length+3) (76+5*L.length+P.length) := by
  have f := wired h
  let q := Block.classify c.expand L
  have hq : q.1.length ≤ L.length := by
    simp only [q,Block.classify_eq]
    exact List.length_filter_le _ _
  have h0 := f.init.single (mem a (regs c v) [] (flatten rowWords L) [] P) rfl
  have start : Trip M.step Store.width (mem a (regs c v) [] (flatten rowWords L) [] P)
      (loop a c v 0 (flatten rowWords L) [] P) 1 (21+5*L.length+P.length) := by
    apply (M.trip_of_eq (i := 1) h0).mono le_rfl
    simp only [mem_width,flatten_length,List.length_nil]; omega
  obtain ⟨w,hr⟩ := f.read_all c v L 0 [] P
  simp only [List.append_nil,List.length_nil,add_zero,zero_add] at hr
  have hw := drain_trip [] (flatten rowWords q.1).reverse P
    (a := a+5282) (b := a+5285) f.drain (regs c w) [q.2]
  simp only [List.reverse_reverse,List.append_nil,List.length_reverse,flatten_length,
    List.length_cons,List.length_nil,add_zero] at hw
  refine ⟨w,?_⟩
  apply ((start.join hr).join hw).mono <;> omega

end
end Lumii.PlaneCut.Ram.Scan
