import Lumii.PlaneCut.Control.State

/-!
Consing rows in the first pass, then reversing them one at a time,
returns exactly the filtered list with the reference probe offset.
Keeping the original order matters for the later sorting meters.
-/

namespace Lumii.PlaneCut.Control
noncomputable section
open Input Direct

variable (P : Program) (w : Pending) (S : List Frame) (c : Cell)

private theorem drain (A L : List Row) (e : ℝ)
    (h : ((A.reverse ++ L).map Row.key).Nodup) :
    Travels P (.flow c true ⟨A,L,e,h⟩,.more w::S)
      (.enter w.depth ⟨A.reverse ++ L,h⟩ c w.limit (w.offset+e) w.acc.answer,.more w::S)
      (A.length+1) (18 + 5*(A.length+L.length) + saved (.more w::S)) := by
  induction A generalizing L with
  | nil =>
    apply (one P _).mono le_rfl
    simp only [size,Job.size,tick,List.length_nil]
    omega
  | cons r A ih =>
    have h' : ((A.reverse ++ (r::L)).map Row.key).Nodup := by
      simpa only [List.reverse_cons,List.append_assoc,List.singleton_append] using h
    have eq : (⟨(r::A).reverse ++ L,h⟩ : Block) = ⟨A.reverse ++ (r::L),h'⟩ := by
      simp only [List.reverse_cons,List.append_assoc,List.singleton_append]
    rw [eq]
    apply (Travels.before _ (ih _ h')).mono
    · rw [List.length_cons]; omega
    · simp only [size,Job.size,List.length_cons]
      omega

private theorem filter (A L : List Row) (e : ℝ)
    (h : ((A.reverse ++ L).map Row.key).Nodup) (B : Block)
    (hb : B.data = A.reverse ++ (Block.classify c.expand L).1) :
    Travels P (.flow c false ⟨A,L,e,h⟩,.more w::S)
      (.enter w.depth B c w.limit (w.offset+(e+(Block.classify c.expand L).2)) w.acc.answer,
        .more w::S)
      (A.length+2*L.length+2) (18+5*(A.length+L.length)+saved (.more w::S)) := by
  induction L generalizing A e with
  | nil =>
    have he : B = ⟨A.reverse ++ [],h⟩ := by cases B; exact Block.mk.injEq .. |>.mpr hb
    rw [he,Block.classify,add_zero]
    apply (Travels.before _ (drain P w S c A [] e h)).mono
    · simp; omega
    · simp only [size,Job.size]; omega
  | cons r L ih =>
    by_cases hr : Ram.Conflict.check c.expand r.key = true
    · have h' : (((r::A).reverse ++ L).map Row.key).Nodup := by
        simpa only [List.reverse_cons,List.append_assoc,List.singleton_append] using h
      have hb' : B.data = (r::A).reverse ++ (Block.classify c.expand L).1 := by
        simpa only [Block.classify,hr,↓reduceIte,List.reverse_cons,List.append_assoc,
          List.singleton_append] using hb
      have t := one P (.flow c false ⟨A,r::L,e,h⟩,.more w::S)
      simp only [tick,hr,↓reduceIte] at t
      simp only [Block.classify,hr,↓reduceIte]
      apply (t.join (ih (r::A) e h' hb')).mono
      · simp only [List.length_cons]; omega
      · simp only [size,Job.size,List.length_cons]; omega
    · have h' : ((A.reverse ++ L).map Row.key).Nodup :=
        h.sublist ((List.Sublist.cons r (List.Sublist.refl L)).append_left A.reverse |>.map _)
      have hb' : B.data = A.reverse ++ (Block.classify c.expand L).1 := by
        simpa only [Block.classify,hr,Bool.false_eq_true,↓reduceIte] using hb
      have t := one P (.flow c false ⟨A,r::L,e,h⟩,.more w::S)
      simp only [tick,hr,Bool.false_eq_true,↓reduceIte,Ram.Conflict.probe_eq] at t
      simp only [Block.classify,hr,Bool.false_eq_true,↓reduceIte,← add_assoc e]
      apply (t.join (ih A (e+r.pay c.expand.band.probe) h' hb')).mono
      · simp only [List.length_cons]; omega
      · simp only [size,Job.size,List.length_cons]; omega

theorem flow_spec :
    let q := w.rows.scan c.expand
    Travels P (.visit {w with todo := c::w.todo},S)
      (.enter w.depth q.1 c w.limit (w.offset+q.2) w.acc.answer,.more w::S)
      (2*w.rows.data.length+3)
      (30+10*w.rows.data.length+10*w.todo.length+saved S) := by
  have h := filter P w S c [] w.rows.data 0 w.rows.distinct (w.rows.scan c.expand).1 rfl
  rw [zero_add] at h
  apply (Travels.before _ h).mono
  · simp only [List.length_nil]; omega
  · simp only [saved_cons,Frame.size,Pending.size,List.length_nil,List.length_cons,size,Job.size]
    omega

end
end Lumii.PlaneCut.Control
