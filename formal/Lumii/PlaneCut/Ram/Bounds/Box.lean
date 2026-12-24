import Lumii.PlaneCut.Ram.Bounds

namespace Lumii.PlaneCut.Ram.Bounds
noncomputable section
open Input Device Control Scan

variable {M : Machine} {a : ℕ}

def extentMax (L : List Row) := L.foldr (fun r b => max (Boot.radius r) b) 0

theorem extent_nonneg (L : List Row) : 0 ≤ extentMax L := by
  induction L with
  | nil => exact le_rfl
  | cons r L ih => exact ih.trans (le_max_right (Boot.radius r) _)

theorem Wired.collect (h : Wired M a) (L : List Row) (v : Fin 15 → ℝ)
    (k : ℕ) (x e : ℝ) (A : List ℝ) (hx : 0 ≤ x) :
    ∃ w, Trip M.step Store.width (mem (a+6) (fields v k x e) [] (flatten rowWords L) A [])
      (mem (a+61) (fields w (k+L.length) (max x (extentMax L)) (e+(L.map Row.outside).sum))
        [] [] ((flatten rowWords L).reverse ++ A) [])
      (55*L.length+1) (75+5*L.length+A.length) := by
  induction L generalizing v k x e A with
  | nil =>
    have hf : M.Fits (a+6) ([.pop 0 (a+61)] ++ (readCode a).tail) := h.read
    have he := hf.left.single (mem (a+6) (fields v k x e) [] [] A []) rfl
    simp only [extentMax,List.foldr_nil,max_eq_left hx,List.map_nil,List.sum_nil,add_zero,
      List.length_nil]
    refine ⟨v,(M.trip_of_eq (i := 1) he).mono le_rfl ?_⟩
    simp only [mem_width,List.length_nil]; omega
  | cons r L ih =>
    have he : flatten rowWords (r::L) = words r ++ flatten rowWords L := rfl
    rw [show extentMax (r::L) = max (Boot.radius r) (extentMax L) from rfl,← max_assoc,
      List.map_cons,List.sum_cons,← add_assoc,List.length_cons,show k+(L.length+1) = k+1+L.length by omega,
      he,List.reverse_append,List.append_assoc]
    obtain ⟨w,ht⟩ := ih (Group.incoming r v) (k+1) (max x (Boot.radius r))
      (e+r.outside) ((words r).reverse ++ A) (hx.trans (le_max_left _ _))
    refine ⟨w,((M.trip_of_eq (h.row_eq v r k x e (flatten rowWords L) A)).join ht).mono ?_ ?_⟩
    · omega
    · simp only [mem_width,List.length_nil,List.length_append,List.length_reverse,words_length,
        flatten_length]; omega

theorem bounds_trip (h : M.Fits a (code a)) (v : Fin 15 → ℝ) (D : Block) :
    ∃ w, Trip M.step Store.width (mem a v [] (flatten rowWords D.data) [] [])
      (mem (a+68) (fields w D.data.length D.bound (D.data.map Row.outside).sum)
        [] (flatten rowWords D.data) [] [])
      (70*D.data.length+12) (75+5*D.data.length) := by
  have f := wired h
  let L := flatten rowWords D.data
  have h0 := f.start_eq v L
  obtain ⟨w,hc⟩ := f.collect D.data v 0 0 0 [] le_rfl
  simp only [zero_add,max_eq_right (extent_nonneg _),List.append_nil,List.length_nil,add_zero] at hc
  let e := (D.data.map Row.outside).sum
  let x := extentMax D.data
  have hg := drain_trip [] L.reverse [] (a := a+61) (b := a+64) f.drain
    (fields w D.data.length x e) []
  simp only [List.reverse_reverse,List.append_nil,List.length_reverse,List.length_nil,add_zero] at hg
  have hd := f.done_eq w D.data.length x e L
  have hb : 1+x = D.bound := by simp only [x,extentMax,Boot.radius_eq,Block.bound]
  rw [hb] at hd
  refine ⟨w,((((M.trip_of_eq h0).join hc).join hg).join (M.trip_of_eq hd)).mono ?_ ?_⟩
  · rw [show L.length = _ from flatten_length rowWords D.data]; omega
  · simp only [mem_width,List.length_nil,L,flatten_length]; omega

end
end Lumii.PlaneCut.Ram.Bounds
