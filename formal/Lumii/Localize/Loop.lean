import Lumii.Localize.Search
import Lumii.Driver.Build.Tape

/-!
Save a sorted list once. Each iteration exposes one child on the row tape
and leaves the unprocessed suffix below the child's operands. The child's
answer updates the accumulator without moving that suffix.
-/

open Lumii.Driver Lumii.Driver.Build Lumii.PlaneCut.Ram Lumii.PlaneCut.Ram.Rewrite

namespace Lumii.Localize

variable {A B I : Type} [Pack A] [Pack B]

noncomputable def pending (a : A) (L : List B) (s : List ℝ) : Stacks :=
  ⟨words a ++ (rows L ++ s),[],[],[]⟩

noncomputable def returned (a : A) (s : List ℝ) : Stacks := ⟨words a ++ s,[],[],[]⟩

def saveCode (A B : Type) [Pack A] [Pack B] : Part := (Net.unit (A × B)).backup

theorem save_run (A B : Type) [Pack A] [Pack B] :
    ∃ C : ℕ, ∀ (a : A) (L : List B) (s : List ℝ),
      (saveCode A B).Runs (frame a L s) (Part.counted L.length (pending a L s))
        (C * (L.length+1)) (C * (L.length+1) + s.length) := by
  let X := A × List B
  have h := Build.backup (I := fun _ : X => B) (a := Prod.fst) (b := fun _ => id)
    (c := fun _ _ => ()) Prod.snd
    (Net.Rep.unit (fun t : Σ _ : X, B => (t.1.1,t.2)))
  obtain ⟨C,hC⟩ := h
  refine ⟨C, fun a L s => ?_⟩
  simpa [tape, layout, frame, saved, len, Part.counted, pending, saveCode] using hC (a,L) s

def resumeCode (A : Type) [Pack A] : Part :=
  let i := Net.refl (A × ℝ)
  (i.snd.pair i.fst).header

theorem resume_run (A : Type) [Pack A] :
    ∃ C : ℕ, ∀ (a : A) (n : ℕ) (s : List ℝ),
      (resumeCode A).Runs (returned a ((n:ℝ) :: s)) (Part.counted n (returned a s))
        C (C + s.length) := by
  have i := Net.Rep.refl (fun x : A × ℕ => (x.1,(x.2:ℝ)))
  obtain ⟨C,h⟩ := (i.snd.pair i.fst).header (fun _ => ([] : List Unit)) 1
  refine ⟨C, fun a n s => ?_⟩
  simpa [len, returned, Part.counted, resumeCode] using h (a,n) s

/- Unlike a fixed-count scan, a window loop may drop several records at once. -/
private theorem restart {p : Part} {x y z : Stacks} {t b t' b' : ℕ} (n : ℕ)
    (head : p.Runs (Part.counted n x) y t b) (tail : p.times.Runs y z t' b') :
    p.times.Runs (Part.counted (n+1) x) z (Part.countGate.size+t+t')
      (max (21+x.size+Part.countGate.size) (max b b')) := by
  let k := ((n+1 : ℕ) : ℝ)
  have he : Part.countGate.eval ⟨[k],[],[],[]⟩ = (true,⟨[(n:ℝ)],[],[],[]⟩) := by
    rw [Rule.eval, Part.countGate, Tree.eval]
    split
    · rename_i h
      exact ((not_le.mpr (show 0 < k by unfold k; positivity)) ((Expr.yes_weak ..).mp h)).elim
    · change (true,(⟨[k-1],[],[],[]⟩ : Stacks)) = _
      simp [k]
  refine (Part.next (s := x) ⟨rfl,rfl,rfl,rfl⟩ he head tail).mono le_rfl ?_
  simp only [Quad.join, Quad.size, List.length_append, List.length_cons, List.length_nil]
  omega

def Consumes (p : Part) (c : ℕ) (b : I → B) (T : List I → ℕ) (f : List I → A → A) : Prop :=
  ∀ (L : List I) (a : A) (s : List ℝ),
    p.Runs (frame a (L.map b) s) (returned (f L a) s)
      (c * T L) (c * (L.length+1) + s.length)

def Peels (A : Type) [Pack A] (p : Part) (c : ℕ) (b : I → B) (v : I → ℝ) : Prop :=
  ∀ (i : I) (L : List I) (a : A) (s : List ℝ),
    p.Runs (Part.counted L.length (pending a ((i::L).map b) s))
      (frame a ((front v i L).map b) (((rest v i L).length:ℝ) :: (rows ((rest v i L).map b) ++ s)))
      (c * ((front v i L).length+1)) (c * (L.length+2) + s.length)

def loopCode (A : Type) [Pack A] (peel child : Part) : Part :=
  (peel.seq (child.seq (resumeCode A))).times

private theorem step_bounds (g a w p q r n m k u t' s : ℕ)
    (hm : m ≤ n+1) (hk : k ≤ n) (hu : m+1 ≤ u) :
    let c := 22 + g + a + w + p + q + r
    g + (p*(m+1) + (q*u + r)) + c*(1+t') ≤ c*(1+(u+t')) ∧
    max (21 + (a + (w*(n+1)+s)) + g)
      (max (max (p*(n+2)+s) (max (q*(m+1)+(w*k+s+1)) (r+(w*k+s)))) (c*(k+1)+s))
      ≤ c*(n+2)+s := by
  intro c
  constructor
  · have hgu := Nat.le_mul_of_pos_right (g+r) (by omega : 0 < u)
    have hpu := Nat.mul_le_mul_left p hu
    have hc : (g+r+p+q)*u ≤ c*u := Nat.mul_le_mul_right u (by unfold c; omega)
    simp only [Nat.add_mul] at hc hgu
    rw [Nat.mul_add c 1, Nat.mul_add c 1, Nat.mul_add c u]
    omega
  · have htail := Nat.mul_le_mul_left c (show k+1 ≤ n+2 by omega)
    have hw := Nat.mul_le_mul_left w (show k ≤ n+1 by omega)
    have hq := Nat.mul_le_mul_left q (show m+1 ≤ n+2 by omega)
    have hbig : 22+g+a+w*(n+1)+p*(n+2)+q*(n+2)+r ≤ c*(n+2) := by
      have h := Nat.le_mul_of_pos_right (22+g+a+r) (by omega : 0 < n+2)
      have hw' := Nat.mul_le_mul_left w (by omega : n+1 ≤ n+2)
      unfold c
      simp only [Nat.add_mul] at h ⊢
      omega
    omega

theorem loop_run (A B : Type) [Pack A] [Pack B] (peel child : Part) (P Q : ℕ) :
    ∃ c : ℕ, ∀ {I : Type} (b : I → B) (v : I → ℝ) (T : List I → ℕ) (f : List I → A → A),
      Peels A peel P b v → Consumes child Q b T f → (∀ L, L.length+1 ≤ T L) →
      ∀ (L : List I) (a : A) (s : List ℝ),
      (loopCode A peel child).Runs (Part.counted L.length (pending a (L.map b) s))
        (returned ((windows v L).foldl (fun x U => f U x) a) s)
        (c * (1 + ((windows v L).map T).sum)) (c * (L.length+1) + s.length) := by
  obtain ⟨R,hr⟩ := resume_run A
  let c := 22 + Part.countGate.size + width A + width B + P + Q + R
  refine ⟨c, ?_⟩
  intro I b v T f hp hq ht L a s
  induction L using windows.induct v generalizing a with
  | case1 =>
    have he : pending a ([] : List B) s = returned a s := by simp [pending, returned, rows]
    rw [windows, List.map_nil, he]
    refine (Part.zero_times _ (returned a s)).mono ?_ ?_ <;>
      simp [returned, Quad.size, c] <;> omega
  | case2 i L ih =>
    let X := front v i L
    let Y := rest v i L
    let s' := rows (Y.map b) ++ s
    have move := hr (f X a) Y.length s'
    have step := (hp i L a s).join ((hq X a ((Y.length : ℝ) :: s')).join move)
    have h := restart (x := pending a ((i::L).map b) s) L.length step (ih (f X a))
    have hb := step_bounds Part.countGate.size (width A) (width B) P Q R
      L.length X.length Y.length (T X) ((windows v Y).map T).sum s.length
      (by simpa only [X,front,List.length_cons] using
        Nat.succ_le_succ (List.takeWhile_sublist (l:=L) (fun j => decide (v j ≤ v i + 4))).length_le)
      (rest_length v i L) (ht X)
    rw [windows, List.foldl_cons, List.map_cons (f := T), List.sum_cons]
    refine h.mono hb.1 ?_
    simpa only [pending, Quad.size, List.length_append, List.length_map, List.length_cons,
      words_length, rows_length, List.length_nil, Nat.add_zero, s', X, Y, c] using hb.2

end Lumii.Localize
