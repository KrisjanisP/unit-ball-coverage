import Lumii.PlaneCut.Control.Boot

/-! Correctness and resource bounds for the boot controller's grouping pass. -/

namespace Lumii.PlaneCut.Control.Boot
noncomputable section
open Input Direct

private theorem step_then (P : Program) {s u v : Boot} {k b : ℕ}
    (h : next P s = u) (tail : Trip (next P) width u v k b) :
    Trip (next P) width s v (1+k) (max (width s) b) := by
  subst u
  exact Trip.before s tail

private theorem rewind_spec (P : Program) (T A B : List Row) (n t : ℕ)
    (h : ((A.reverse ++ B).map Row.key).Nodup) :
    Trip (next P) width (.rewind T A B n t h) (.ready T ⟨A.reverse ++ B,h⟩ n t)
      (A.length+1) (6+5*(T.length+A.length+B.length)) := by
  induction A generalizing B with
  | nil =>
    apply (Trip.single (next P) width _).mono le_rfl
    refine max_le ?_ ?_ <;> simp only [next,width,List.length_nil] <;> omega
  | cons s A ih =>
    have h' : ((A.reverse ++ s::B).map Row.key).Nodup := by
      simpa only [List.reverse_cons,List.append_assoc,List.singleton_append] using h
    have e : (⟨(s::A).reverse ++ B,h⟩ : Block) = ⟨A.reverse ++ s::B,h'⟩ := by
      simp only [List.reverse_cons,List.append_assoc,List.singleton_append]
    rw [e]
    apply (Trip.before (Boot.rewind T (s::A) B n t h) (ih (s::B) h')).mono
    · simp only [List.length_cons]; omega
    · refine max_le ?_ ?_ <;> simp only [width,List.length_cons] <;> omega

private theorem seek_spec (P : Program) (T : List Row) (r : Row) (A B : List Row)
    (n t : ℕ) (h : ((A.reverse ++ (Input.insert r B).1).map Row.key).Nodup)
    (D : Block) (hD : D.data = A.reverse ++ (Input.insert r B).1) :
    Trip (next P) width (.seek T r A B n t h)
      (.ready T D n (t+(Input.insert r B).2))
      (A.length+2*B.length+2) (20+5*(T.length+A.length+B.length)) := by
  induction B generalizing A t with
  | nil =>
    have e : D = ⟨A.reverse ++ [r],h⟩ := by
      cases D
      exact (Block.mk.injEq ..).mpr hD
    rw [e]
    simp only [Input.insert,add_zero]
    apply (Trip.before (Boot.seek T r A [] n t h) (rewind_spec P T A [r] n t h)).mono
    · simp only [List.length_nil]; omega
    · refine max_le ?_ ?_ <;> simp only [width,List.length_nil,List.length_cons] <;> omega
  | cons s B ih =>
    by_cases hs : same r s = true
    · have hk := (same_iff r s).mp hs
      have h' : ((A.reverse ++ s.accumulate r::B).map Row.key).Nodup := by
        simpa only [Input.insert,hk,↓reduceIte] using h
      have e : D = ⟨A.reverse ++ s.accumulate r::B,h'⟩ := by
        cases D
        apply (Block.mk.injEq ..).mpr
        simpa only [Input.insert,hk,↓reduceIte] using hD
      have he : next P (.seek T r A (s::B) n t h) =
          .rewind T A (s.accumulate r::B) n (t+1) h' := by
        simp only [next,hs,↓reduceDIte]
      rw [e]
      simp only [Input.insert,hk,↓reduceIte]
      apply (step_then P he (rewind_spec P T A (s.accumulate r::B) n (t+1) h')).mono
      · simp only [List.length_cons]; omega
      · refine max_le ?_ ?_ <;> simp only [width,List.length_cons] <;> omega
    · have hk := mt (same_iff r s).mpr hs
      have h' : (((s::A).reverse ++ (Input.insert r B).1).map Row.key).Nodup := by
        simpa only [Input.insert,hk,↓reduceIte,List.reverse_cons,List.append_assoc,
          List.singleton_append] using h
      have hD' : D.data = (s::A).reverse ++ (Input.insert r B).1 := by
        simpa only [Input.insert,hk,↓reduceIte,List.reverse_cons,List.append_assoc,
          List.singleton_append] using hD
      have he : next P (.seek T r A (s::B) n t h) =
          .seek T r (s::A) B n (t+1) h' := by
        simp only [next,hs,Bool.false_eq_true,↓reduceDIte]
      simp only [Input.insert,hk,↓reduceIte,
        show t+((Input.insert r B).2+1) = t+1+(Input.insert r B).2 by omega]
      apply (step_then P he (ih (s::A) (t+1) h' hD')).mono
      · simp only [List.length_cons]; omega
      · refine max_le ?_ ?_ <;> simp only [width,List.length_cons] <;> omega

private theorem ready_spec (P : Program) (L T : List Row) (n : ℕ) :
    Trip (next P) width (.ready (L.reverse ++ T) (Block.ofList []) n 0)
      (.ready T (Block.ofList L) n (group L).2)
      (2*L.length^2+3*L.length) (20+5*(T.length+L.length)) := by
  induction L generalizing T with
  | nil =>
    apply (Trip.refl (next P) width _).mono (Nat.zero_le _)
    simp only [width,Block.ofList,group_nil,List.length_nil,List.reverse_nil,List.nil_append]
    omega
  | cons r L ih =>
    have first := ih (r::T)
    have h := insert_keys_nodup r (group L).1 (group_keys_nodup L)
    have hd : (Block.ofList (r::L)).data =
        [].reverse ++ (Input.insert r (group L).1).1 := by
      simp only [Block.ofList,group_cons,List.reverse_nil,List.nil_append]
    have second := seek_spec P T r [] (group L).1 n (group L).2 h (Block.ofList (r::L)) hd
    have tail := Trip.before (Boot.ready (r::T) (Block.ofList L) n (group L).2) second
    have hg := group_length_le L
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append]
    rw [show (group (r::L)).2 = (group L).2 + (Input.insert r (group L).1).2 from rfl]
    apply (first.join tail).mono
    · simp only [List.length_nil,List.length_cons]
      nlinarith
    · refine max_le ?_ (max_le ?_ ?_) <;>
        simp only [width,Block.ofList,List.length_nil,List.length_cons] <;> omega

private theorem collect_spec (P : Program) (L T : List Row) (n : ℕ) :
    Trip (next P) width (.collect L T n)
      (.ready (L.reverse ++ T) (Block.ofList []) (n+L.length) 0)
      (L.length+1) (20+5*(L.length+T.length)) := by
  induction L generalizing T n with
  | nil =>
    apply (Trip.single (next P) width _).mono le_rfl
    refine max_le ?_ ?_ <;> simp only [next,width,List.length_nil] <;> omega
  | cons r L ih =>
    have tail := ih (r::T) (n+1)
    rw [show n+1+L.length = n+(r::L).length by simp only [List.length_cons]; omega] at tail
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append]
    apply (Trip.before (Boot.collect (r::L) T n) tail).mono
    · simp only [List.length_cons]; omega
    · refine max_le ?_ ?_ <;> simp only [width,List.length_cons] <;> omega

theorem group_spec (P : Program) (L : List Row) :
    Trip (next P) width (start L) (.ready [] (Block.ofList L) L.length (group L).2)
      (4*(L.length+1)^2) (20+5*L.length) := by
  have first := collect_spec P L [] 0
  have second := ready_spec P L [] L.length
  simp only [zero_add,List.length_nil,add_zero] at first second
  apply (first.join second).mono
  · nlinarith
  · simp

end
end Lumii.PlaneCut.Control.Boot
