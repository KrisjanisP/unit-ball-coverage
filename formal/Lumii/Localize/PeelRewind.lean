import Lumii.Localize.PeelScan

/-!
Return a counted prefix of the right stack to the left, also placing
the image of each row under a fixed operand header. The image is the
row itself for overlap rows and the empty record for all other rows.
-/

open Lumii.Driver Lumii.Driver.Build Lumii.PlaneCut.Ram Lumii.PlaneCut.Ram.Rewrite

namespace Lumii.Localize.Peel

variable {B D : Type} [Pack B] [Pack D]

private def backBody (H : Type) [Pack H] (copy : Net B D) :
    Net ((ℝ × H) × Unit × B × Unit) ((ℝ × H × D) × B × Unit × Unit) :=
  let f := Net.refl ((ℝ × H) × Unit × B × Unit)
  let z := f.snd.snd.fst
  let out := f.fst.fst.pair (f.fst.snd.pair (z.trans copy))
  out.pair (z.pair (f.snd.fst.pair f.snd.snd.snd))

def back (H : Type) [Pack H] (copy : Net B D) : Part :=
  (backBody H copy).part.times

def backCost (H : Type) [Pack H] (copy : Net B D) :=
  Part.countGate.size + cost (backBody H copy)

variable {H : Type} [Pack H] {copy : Net B D} {d : B → D}

private theorem back_step_one (hc : copy.Rep id d) (z : B) (n : ℝ) (h : H)
    (s t r : List ℝ) :
    Step (backBody H copy).part
      ⟨n :: (words h ++ s),t,words z ++ r,[]⟩
      ⟨n :: (words h ++ (words (d z) ++ s)),words z ++ t,r,[]⟩
      (cost (backBody H copy)) := by
  let input (y : B) := ((n,h),(),y,())
  have f := Net.Rep.refl input
  have y := f.snd.snd.fst
  have out := f.fst.fst.pair (f.fst.snd.pair (y.trans hc))
  have g : (backBody H copy).Rep input (fun y => ((n,h,d y),y,(),())) :=
    out.pair (y.pair (f.snd.fst.pair f.snd.snd.snd))
  simpa only [input,ports,Quad.join,words_prod,words_unit,words_real,List.append_assoc,
    List.cons_append,List.nil_append] using ports_step g z ⟨s,t,r,[]⟩

private theorem back_loop (hc : copy.Rep id d) (L : List B) (h : H) (s t r : List ℝ) :
    Step (back H copy)
      (Part.counted L.length ⟨words h ++ s,t,rows L ++ r,[]⟩)
      ⟨words h ++ (rows (L.map d).reverse ++ s),rows L.reverse ++ t,r,[]⟩
      (backCost H copy * (L.length+1)) := by
  induction L generalizing s t with
  | nil =>
    simp only [List.length_nil,Nat.zero_add,Nat.mul_one]
    exact (zero (backBody H copy).part ⟨words h ++ s,t,r,[]⟩).mono (Nat.le_add_right _ _)
  | cons z l ih =>
    have f := back_step_one hc z l.length h s t (rows l ++ r)
    have g := ih (words (d z) ++ s) (words z ++ t)
    have run := more l.length (x := ⟨words h ++ s,t,words z ++ (rows l ++ r),[]⟩) f g
    simp only [List.length_cons,List.map_cons,rows_cons,rows_rev_cons,List.append_assoc]
    rw [Nat.mul_succ (backCost H copy) (l.length+1),Nat.add_comm _ (backCost H copy)]
    exact run

theorem back_step (hc : copy.Rep id d) (L : List B) (h : H) (s t r : List ℝ) :
    Step (back H copy)
      ⟨(L.length:ℝ) :: (words h ++ s),t,rows L.reverse ++ r,[]⟩
      ⟨words h ++ (rows (L.map d) ++ s),rows L ++ t,r,[]⟩
      (backCost H copy * (L.length+1)) := by
  simpa only [List.map_reverse,List.reverse_reverse,List.length_reverse,Part.counted]
    using back_loop hc L.reverse h s t r

omit [Pack B] in
theorem rows_unit_map (L : List B) : rows (L.map (fun _ => ())) = [] := by
  induction L with
  | nil => rfl
  | cons z l ih => rw [List.map_cons,rows_cons,words_unit,List.nil_append,ih]

end Lumii.Localize.Peel
