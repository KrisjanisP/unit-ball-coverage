import Lumii.Driver.Header
import Lumii.Driver.Forward
import Lumii.Driver.Rewind

/-!
Use a forward scan and its return pass to replace the active tape and a
saved copy. Either record type can have width zero. Both passes run on
the four stacks of the planar device.
-/

open Lumii.PlaneCut.Ram Lumii.PlaneCut.Ram.Rewrite
namespace Lumii.Driver
noncomputable section
variable {X A H P B C D : Type} [Pack A] [Pack H] [Pack P] [Pack B] [Pack C] [Pack D]
  {I : X → Type}

def tape (L : (x : X) → List (I x)) (b : (x : X) → I x → B) : X → List B :=
  fun x => (L x).map (b x)

omit [Pack B] in
@[simp] theorem tape_length (L : (x : X) → List (I x)) (b : (x : X) → I x → B) (x : X) :
    (tape L b x).length = (L x).length := List.length_map _

@[simp] theorem rows_unit (L : List Unit) : rows L = [] :=
  List.eq_nil_of_length_eq_zero (by simp)

def saved (a : X → H) (L : X → List B) (p : X → List P) : Layout X :=
  fun x s => frame (a x) (L x) (rows (p x) ++ s)

@[simp] theorem saved_unit (a : X → H) (L : X → List B) (p : X → List Unit) :
    saved a L p = layout a L := by
  funext x s
  simp [saved,layout]

private theorem count_three (a : X → H) (L : X → List B) (p : X → List P)
    (hp : ∀ x, (p x).length = (L x).length) :
    Flow 1 (len L) (saved a L p)
      (fun x s => ⟨((L x).length:ℝ) :: ((L x).length:ℝ) :: ((L x).length:ℝ) ::
        (words (a x) ++ (rows (p x) ++ s)),rows (L x),[],[]⟩) := by
  have h := Circuit.refl (fun x => ((L x).length:ℝ))
  have r := (header (h.pair (h.pair h)) L 1).spare
    (fun x => words (a x) ++ rows (p x)) (width H + width P) (by
      intro x
      simp only [List.length_append,words_length,rows_length,hp,len,Nat.mul_add,Nat.add_mul]
      omega)
  exact r.congr (fun _ => rfl) (by intros; simp [saved,frame]) (by intros; simp)

theorem stream (L : (x : X) → List (I x)) (a : X → A) (h : X → H)
    (p : (x : X) → I x → P) (b : (x : X) → I x → B)
    (c : (x : X) → I x → C) (d : (x : X) → I x → D)
    (step : (x : X) → H → I x → H)
    (hc : Circuit (fun t : Σ x, H × I x => (a t.1, t.2.1, p t.1 t.2.2, b t.1 t.2.2))
      (fun t => (step t.1 t.2.1 t.2.2, c t.1 t.2.2, d t.1 t.2.2))) :
    Flow 1 (len (tape L b)) (saved (fun x => (a x,h x)) (tape L b) (tape L p))
      (saved (fun x => (a x,(L x).foldl (step x) (h x))) (tape L c) (tape L d)) := by
  let t (x : X) := ((L x).length : ℝ)
  have pre := count_three (fun x => (a x,h x)) (tape L b) (tape L p) (by simp)
  have mid := forward L (fun x => (t x,t x,a x)) h p b c d step (by
    let input := fun u : Σ x, H × I x => ((t u.1,t u.1,a u.1),u.2.1,p u.1 u.2.2,b u.1 u.2.2)
    have v := Circuit.refl input
    exact (v.fst.snd.snd.pair v.snd).trans hc)
  let z x := (L x).foldl (step x) (h x)
  have post := rewind L (fun x => (t x,a x,z x)) c d
  refine pre.seq (Flow.seq (v := fun x s =>
    ⟨t x :: (words (t x,a x,z x) ++ s),[],rows (((L x).map (c x)).reverse),
      rows (((L x).map (d x)).reverse)⟩) ?_ ?_)
  · refine mid.congr (by simp [len]) (by intros; simp [t,tape]) ?_
    intro x s
    simp only [words_prod,words_real,List.cons_append,List.nil_append,List.append_assoc,z]
  · refine post.congr (by simp [len]) (fun _ _ => rfl) ?_
    intro x s
    simp only [saved,frame,tape,t,z,List.length_map,words_prod,words_real,
      List.cons_append,List.nil_append,List.append_assoc]

theorem remap {a : X → H} {p : (x : X) → I x → P} {b : (x : X) → I x → B}
    {c : (x : X) → I x → C} {d : (x : X) → I x → D}
    (L : (x : X) → List (I x))
    (hc : Circuit (fun t : Σ x, I x => (a t.1, p t.1 t.2, b t.1 t.2))
      (fun t => (c t.1 t.2, d t.1 t.2))) :
    Flow 1 (len (tape L b)) (saved a (tape L b) (tape L p))
      (saved a (tape L c) (tape L d)) := by
  have hs := stream L a (fun _ => ()) p b c d (fun _ _ _ => ()) (by
    let u := fun t : Σ x, Unit × I x => (a t.1,t.2.1,p t.1 t.2.2,b t.1 t.2.2)
    have v := Circuit.refl u
    exact (Circuit.unit u).pair ((v.fst.pair v.snd.snd).trans
      (hc.pull (fun t : Σ x, Unit × I x => ⟨t.1,t.2.2⟩))))
  exact hs.congr (fun _ => rfl) (by intros; simp [saved,frame]) (by intros; simp [saved,frame])

end
end Lumii.Driver
