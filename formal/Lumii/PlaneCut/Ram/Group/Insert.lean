import Lumii.PlaneCut.Ram.Group

/-!
Use the actual first-match comparison count, including an unsuccessful
walk to the end of tape 0. The cost of returning the skipped prefix is
paid once per unequal comparison. No counter is needed on the machine.
-/

namespace Lumii.PlaneCut.Ram.Group
noncomputable section
open Input Device Control Scan

variable {M : Machine} {a : ℕ} (v : Fin 15 → ℝ)

theorem Wired.rewind_trip (h : Wired M a) (L T A : List ℝ) :
    Trip M.step Store.width (mem (a+84) v [] L T A)
      (mem (a+3) v [] (A.reverse ++ L) T []) (3*A.length+1)
      (23+L.length+T.length+A.length) := by
  induction A generalizing L with
  | nil =>
    have hf : M.Fits (a+84) ([.pop 2 (a+3)] ++ (rewindCode a).tail) := h.rewind
    have he := hf.left.single (mem (a+84) v [] L T []) rfl
    apply (M.trip_of_eq (i := 1) he).mono le_rfl
    simp only [mem_width,List.length_nil]; omega
  | cons x A ih =>
    have he : M.step^[3] (mem (a+84) v [] L T (x::A)) = mem (a+84) v [] (x::L) T A := by
      refine h.rewind.line rfl ?_
      simp only [rewindCode,Line,pop2,push0,pc,or_true,true_or,true_and,eq_self]
      rfl
    rw [List.reverse_cons,List.append_assoc,List.singleton_append]
    apply ((M.trip_of_eq he).join (ih (x::L))).mono
    · rw [List.length_cons]; omega
    · simp only [mem_width,List.length_nil,List.length_cons]; omega

theorem Wired.insert_trip (h : Wired M a) (r : Row) (B : List Row) (T A : List ℝ) :
    ∃ w, Trip M.step Store.width
      (mem (a+13) (incoming r v) [] (flatten rowWords B) T A)
      (mem (a+3) w [] (A.reverse ++ flatten rowWords (Input.insert r B).1) T [])
      (61*(Input.insert r B).2+12+3*A.length)
      (55+5*B.length+T.length+A.length) := by
  induction B generalizing v A with
  | nil =>
    have hf : M.Fits (a+13) ([.pop 0 (a+74)] ++ (headCode a).tail) := h.head
    have he : M.step^[1] (mem (a+13) (incoming r v) [] [] T A) =
        mem (a+74) (incoming r v) [] [] T A := hf.left.single _ rfl
    have hg := (M.trip_of_eq he).join (M.trip_of_eq (h.fresh_eq r v T A))
    have hp := h.rewind_trip (incoming r v) (words r) T A
    have e : flatten rowWords [r] = words r := List.append_nil _
    rw [Input.insert,e]
    refine ⟨_,(hg.join hp).mono ?_ ?_⟩
    · omega
    · simp only [mem_width,List.length_nil,words_length]; omega
  | cons s B ih =>
    have hc := h.compare_eq r s v (flatten rowWords B) T A
    by_cases hk : r.key = s.key
    · rw [ite_eq_left hk] at hc
      have hm := h.merge_eq r s v (flatten rowWords B) T A
      have hr := h.rewind_trip (pair r s v) (words (s.accumulate r) ++ flatten rowWords B) T A
      simp only [Input.insert,hk,↓reduceIte]
      refine ⟨_,(((M.trip_of_eq hc).join (M.trip_of_eq hm)).join hr).mono ?_ ?_⟩
      · omega
      · simp only [mem_width,List.length_nil,List.length_append,words_length,flatten_length,
          List.length_cons]; omega
    · rw [ite_eq_right hk] at hc
      have hs := h.skip_eq r s v (flatten rowWords B) T A
      obtain ⟨w,hr⟩ := ih (pair r s v) ((words s).reverse ++ A)
      have he (L : List Row) : flatten rowWords (s::L) = words s ++ flatten rowWords L := rfl
      rw [List.reverse_append,List.reverse_reverse,List.append_assoc] at hr
      simp only [Input.insert,hk,↓reduceIte,he]
      refine ⟨w,(((M.trip_of_eq hc).join (M.trip_of_eq hs)).join hr).mono ?_ ?_⟩
      · rw [List.length_append,List.length_reverse,words_length]; omega
      · simp only [mem_width,List.length_nil,List.length_append,words_length,flatten_length,
          List.length_reverse,List.length_cons]; omega

theorem Wired.group_trip (h : Wired M a) (L : List Row) (T : List ℝ) :
    ∃ w, Trip M.step Store.width
      (mem (a+3) v [] [] ((flatten rowWords L).reverse ++ T) [])
      (mem (a+3) w [] (flatten rowWords (group L).1) T [])
      (22*L.length+61*(group L).2) (55+5*L.length+T.length) := by
  induction L generalizing T with
  | nil =>
    refine ⟨v,(Trip.refl M.step Store.width _).mono (Nat.zero_le _) ?_⟩
    simp only [mem_width,List.length_append,List.length_reverse,flatten_length,List.length_nil]
    omega
  | cons r L ih =>
    have he : flatten rowWords (r::L) = words r ++ flatten rowWords L := rfl
    rw [he,List.reverse_append,List.append_assoc,group_cons]
    obtain ⟨u,hg⟩ := ih ((words r).reverse ++ T)
    have hc := h.read_eq r u (flatten rowWords (group L).1) T
    obtain ⟨w,hi⟩ := h.insert_trip u r (group L).1 T []
    rw [List.reverse_nil,List.nil_append] at hi
    refine ⟨w,((hg.join (M.trip_of_eq hc)).join hi).mono ?_ ?_⟩
    · simp only [List.length_nil,List.length_cons]; omega
    · have hlen := group_length_le L
      simp only [mem_width,List.length_nil,List.length_append,List.length_reverse,words_length,
        flatten_length,List.length_cons]; omega

end
end Lumii.PlaneCut.Ram.Group
