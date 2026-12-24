import Lumii.Driver.Build.Scan
import Lumii.Driver.Stream
import Lumii.Driver.Build.Header

/-! Replace the active tape and a saved copy with a compiled forward and return pass. -/

open Lumii.PlaneCut.Ram Lumii.PlaneCut.Ram.Rewrite

namespace Lumii.Driver.Build

variable {X A H P B C D : Type} [Pack A] [Pack H] [Pack P] [Pack B] [Pack C] [Pack D]
  {I : X → Type}

private def countThreeCode : Part :=
  ((Net.refl ℝ).pair ((Net.refl ℝ).pair (Net.refl ℝ))).header

private theorem count_three (a : X → H) (L : X → List B) (p : X → List P)
    (hp : ∀ x, (p x).length = (L x).length) :
    Executes 1 (len L) (saved a L p)
      (fun x s => ⟨((L x).length : ℝ) :: ((L x).length : ℝ) :: ((L x).length : ℝ) ::
        (words (a x) ++ (rows (p x) ++ s)), rows (L x), [], []⟩) countThreeCode := by
  have h := Net.Rep.refl (fun x => ((L x).length : ℝ))
  have r := ((h.pair (h.pair h)).header L 1).spare
    (fun x => words (a x) ++ rows (p x)) (width H + width P) (by
      intro x
      simp only [List.length_append, words_length, rows_length, hp, len, Nat.mul_add, Nat.add_mul]
      omega)
  exact r.congr (fun _ => rfl) (by intros; simp [saved, frame]) (by intros; simp)

private def streamStep (u : Net (A × H × P × B) (H × C × D)) :
    Net ((ℝ × ℝ × A) × H × P × B) (H × C × D) :=
  let v := Net.refl ((ℝ × ℝ × A) × H × P × B)
  (v.fst.snd.snd.pair v.snd).trans u

def Net.stream (u : Net (A × H × P × B) (H × C × D)) : Part :=
  countThreeCode.seq ((streamStep u).forward.seq (rewindCode (ℝ × A × H) C D))

theorem stream {u : Net (A × H × P × B) (H × C × D)}
    (L : (x : X) → List (I x)) (a : X → A) (h : X → H)
    (p : (x : X) → I x → P) (b : (x : X) → I x → B)
    (c : (x : X) → I x → C) (d : (x : X) → I x → D)
    (step : (x : X) → H → I x → H)
    (hc : u.Rep (fun t : Σ x, H × I x => (a t.1, t.2.1, p t.1 t.2.2, b t.1 t.2.2))
      (fun t => (step t.1 t.2.1 t.2.2, c t.1 t.2.2, d t.1 t.2.2))) :
    Executes 1 (len (tape L b)) (saved (fun x => (a x, h x)) (tape L b) (tape L p))
      (saved (fun x => (a x, (L x).foldl (step x) (h x))) (tape L c) (tape L d)) u.stream := by
  let t (x : X) := ((L x).length : ℝ)
  have pre := count_three (fun x => (a x, h x)) (tape L b) (tape L p) (by simp)
  have mid := Build.forward (u := streamStep u) L (fun x => (t x, t x, a x)) h p b c d step (by
    let input := fun z : Σ x, H × I x => ((t z.1, t z.1, a z.1), z.2.1, p z.1 z.2.2, b z.1 z.2.2)
    have v := Net.Rep.refl input
    exact (v.fst.snd.snd.pair v.snd).trans hc)
  let z x := (L x).foldl (step x) (h x)
  have post := Build.rewind L (fun x => (t x, a x, z x)) c d
  unfold Net.stream
  refine pre.seq (Executes.seq (v := fun x s =>
    ⟨t x :: (words (t x, a x, z x) ++ s), [], rows (((L x).map (c x)).reverse),
      rows (((L x).map (d x)).reverse)⟩) ?_ ?_)
  · refine mid.congr (by simp [len]) (by intros; simp [t, tape]) ?_
    intro x s
    simp only [words_prod, words_real, List.cons_append, List.nil_append, List.append_assoc, z]
  · refine post.congr (by simp [len]) (fun _ _ => rfl) ?_
    intro x s
    simp only [saved, frame, tape, t, z, List.length_map, words_prod, words_real,
      List.cons_append, List.nil_append, List.append_assoc]

private def remapStep (u : Net (H × P × B) (C × D)) :
    Net (H × Unit × P × B) (Unit × C × D) :=
  let v := Net.refl (H × Unit × P × B)
  (Net.unit (H × Unit × P × B)).pair ((v.fst.pair v.snd.snd).trans u)

def Net.remap (u : Net (H × P × B) (C × D)) : Part :=
  (remapStep u).stream

theorem remap {u : Net (H × P × B) (C × D)}
    {a : X → H} {p : (x : X) → I x → P} {b : (x : X) → I x → B}
    {c : (x : X) → I x → C} {d : (x : X) → I x → D}
    (L : (x : X) → List (I x))
    (hc : u.Rep (fun t : Σ x, I x => (a t.1, p t.1 t.2, b t.1 t.2))
      (fun t => (c t.1 t.2, d t.1 t.2))) :
    Executes 1 (len (tape L b)) (saved a (tape L b) (tape L p))
      (saved a (tape L c) (tape L d)) u.remap := by
  have hs := Build.stream (u := remapStep u) L a (fun _ => ()) p b c d (fun _ _ _ => ()) (by
    let input := fun t : Σ x, Unit × I x => (a t.1, t.2.1, p t.1 t.2.2, b t.1 t.2.2)
    have v := Net.Rep.refl input
    exact (Net.Rep.unit input).pair ((v.fst.pair v.snd.snd).trans
      (hc.pull (fun t : Σ x, Unit × I x => ⟨t.1, t.2.2⟩))))
  exact hs.congr (fun _ => rfl) (by intros; simp [saved, frame]) (by intros; simp [saved, frame])

end Lumii.Driver.Build
