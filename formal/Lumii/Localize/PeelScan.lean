import Lumii.Localize.PeelSteps

/-!
Move just the maximal qualifying prefix onto the right stack. The count
guard runs before any row is read. A failed key comparison clears only
the loop counter; in particular the failing row stays on the operand stack.
-/

open Lumii.Driver Lumii.Driver.Build Lumii.PlaneCut.Ram Lumii.PlaneCut.Ram.Rewrite

namespace Lumii.Localize.Peel

variable {B I : Type} [Pack B]

noncomputable def within (v : I → ℝ) (d : ℝ) (i : I) := decide (v i ≤ d)

private abbrev Input (B : Type) := (ℝ × ℝ × ℝ × B) × Unit × Unit × Unit

private def inspect (u : Net B ℝ) :
    Net (Input B) ((Bool × ℝ × ℝ × ℝ × B) × Unit × Unit × Unit) :=
  let i := Net.refl (Input B)
  let j := i.fst.snd.snd
  let test := (j.snd.trans u).le j.fst
  (test.decide.pair i.fst).pair i.snd

private def accept (B : Type) [Pack B] : Net (Input B) ((ℝ × ℝ × ℝ) × Unit × B × Unit) :=
  let i := Net.refl (Input B)
  let j := i.fst.snd
  let out := i.fst.fst.pair ((j.fst.add (Net.one _)).pair j.snd.fst)
  out.pair (i.snd.fst.pair (j.snd.snd.pair i.snd.snd.snd))

private def reject : Net (ℝ × Unit × Unit × Unit) (ℝ × Unit × Unit × Unit) :=
  (Net.zero _).pair (Net.refl _).snd

private def body (u : Net B ℝ) : Part :=
  (inspect u).part.seq (branch (accept B).part reject.part)

def scan (u : Net B ℝ) : Part := (body u).times

private def bodyCost (u : Net B ℝ) :=
  cost (inspect u) + (flagCost + (cost (accept B) + cost reject))

def scanCost (u : Net B ℝ) := Part.countGate.size + bodyCost u + Part.countGate.size

variable {u : Net B ℝ} {b : I → B} {v : I → ℝ}

private theorem inspect_step (hu : u.Rep b v) (i : I) (n k d : ℝ) (s r a : List ℝ) :
    Step (inspect u).part ⟨n :: k :: d :: (words (b i) ++ s),[],r,a⟩
      ((ports (within v d i) () () ()).join ⟨n :: k :: d :: (words (b i) ++ s),[],r,a⟩)
      (cost (inspect u)) := by
  let input (j : I) := ((n,k,d,b j),(),(),())
  have f := Net.Rep.refl input
  have j := f.fst.snd.snd
  have test := (j.snd.trans hu).le j.fst
  have h : (inspect u).Rep input (fun j => ((within v d j,n,k,d,b j),(),(),())) :=
    (test.decide.pair f.fst).pair f.snd
  simpa only [input,ports,Quad.join,words_prod,words_unit,words_real,List.cons_append,
    List.nil_append,List.append_assoc] using ports_step h i ⟨s,[],r,a⟩

private theorem accept_step (z : B) (n k d : ℝ) (s r a : List ℝ) :
    Step (accept B).part ⟨n :: k :: d :: (words z ++ s),[],r,a⟩
      ⟨n :: (k+1) :: d :: s,[],words z ++ r,a⟩ (cost (accept B)) := by
  let input (_ : Unit) := ((n,k,d,z),(),(),())
  have f := Net.Rep.refl input
  have j := f.fst.snd
  have out := f.fst.fst.pair ((j.fst.add (Net.Rep.one input)).pair j.snd.fst)
  have h : (accept B).Rep input (fun _ => ((n,k+1,d),(),z,())) :=
    out.pair (f.snd.fst.pair (j.snd.snd.pair f.snd.snd.snd))
  simpa only [input,ports,Quad.join,words_prod,words_unit,words_real,List.cons_append,
    List.nil_append] using ports_step h () ⟨s,[],r,a⟩

private theorem reject_step (n : ℝ) (s r a : List ℝ) :
    Step reject.part ⟨n :: s,[],r,a⟩ ⟨0 :: s,[],r,a⟩ (cost reject) := by
  let input (_ : Unit) := (n,(),(),())
  have h : reject.Rep input (fun _ => (0,(),(),())) :=
    (Net.Rep.zero input).pair (Net.Rep.refl input).snd
  exact ports_step h () ⟨s,[],r,a⟩

private theorem hit (hu : u.Rep b v) (i : I) (n k d : ℝ) (s r a : List ℝ)
    (hi : within v d i = true) :
    Step (body u) ⟨n :: k :: d :: (words (b i) ++ s),[],r,a⟩
      ⟨n :: (k+1) :: d :: s,[],words (b i) ++ r,a⟩ (bodyCost u) := by
  have h := inspect_step hu i n k d s r a
  rw [hi] at h
  have g := accept_step (b i) n k d s r a
  exact h.seq (choose (accept B).part reject.part true
    (g.mono (Nat.le_add_right _ (cost reject))))

private theorem miss (hu : u.Rep b v) (i : I) (n k d : ℝ) (s r a : List ℝ)
    (hi : within v d i = false) :
    Step (body u) ⟨n :: k :: d :: (words (b i) ++ s),[],r,a⟩
      ⟨0 :: k :: d :: (words (b i) ++ s),[],r,a⟩ (bodyCost u) := by
  have h := inspect_step hu i n k d s r a
  rw [hi] at h
  have g := reject_step n (k :: d :: (words (b i) ++ s)) r a
  exact h.seq (choose (accept B).part reject.part false
    (g.mono (Nat.le_add_left _ (cost (accept B)))))

theorem rows_cons (z : B) (L : List B) : rows (z::L) = words z ++ rows L := rfl

theorem rows_append (U V : List B) : rows (U ++ V) = rows U ++ rows V :=
  List.flatMap_append

theorem rows_rev_cons (z : B) (L : List B) :
    rows (z::L).reverse = rows L.reverse ++ words z := by
  rw [List.reverse_cons,rows_append,rows_cons]
  simp [rows]

private theorem scan_loop (hu : u.Rep b v) (L : List I) (k d : ℝ) (s r a : List ℝ) :
    Step (scan u)
      (Part.counted L.length ⟨k :: d :: (rows (L.map b) ++ s),[],r,a⟩)
      ⟨(k + ((L.takeWhile (within v d)).length : ℝ)) :: d ::
          (rows ((L.dropWhile (within v d)).map b) ++ s),[],
        rows ((L.takeWhile (within v d)).map b).reverse ++ r,a⟩
      (scanCost u * ((L.takeWhile (within v d)).length + 1)) := by
  induction L generalizing k r with
  | nil =>
    simp only [List.takeWhile_nil,List.dropWhile_nil,List.length_nil,Nat.cast_zero,add_zero,
      List.map_nil,List.reverse_nil,Nat.zero_add,Nat.mul_one]
    exact (zero (body u) _).mono (by unfold scanCost; omega)
  | cons i l ih =>
    cases hi : within v d i with
    | true =>
      have h := hit hu i l.length k d (rows (l.map b) ++ s) r a hi
      have tail := ih (k+1) (words (b i) ++ r)
      have run := more l.length
        (x := ⟨k :: d :: (words (b i) ++ (rows (l.map b) ++ s)),[],r,a⟩) h tail
      simp only [List.takeWhile_cons,List.dropWhile_cons,hi,↓reduceIte,List.length_cons,
        List.map_cons,rows_cons,List.append_assoc,rows_rev_cons,Nat.cast_succ]
      rw [add_comm (((l.takeWhile (within v d)).length : ℝ)) 1,← add_assoc]
      refine run.mono ?_
      rw [Nat.mul_succ (scanCost u) ((l.takeWhile (within v d)).length+1)]
      unfold scanCost
      omega
    | false =>
      let x : Stacks := ⟨k :: d :: (words (b i) ++ (rows (l.map b) ++ s)),[],r,a⟩
      have h : Step (body u) (Part.counted l.length x) (Part.counted 0 x) (bodyCost u) := by
        simpa only [x,Part.counted,Nat.cast_zero] using
          miss hu i l.length k d (rows (l.map b) ++ s) r a hi
      simp only [List.takeWhile_cons,List.dropWhile_cons,hi,Bool.false_eq_true,↓reduceIte,
        List.length_cons,List.length_nil,List.map_nil,List.map_cons,List.reverse_nil,
        rows_cons,List.append_assoc,Nat.cast_zero,add_zero,Nat.zero_add,Nat.mul_one]
      exact more l.length h (zero (body u) x)

theorem scan_step (hu : u.Rep b v) (L : List I) (d : ℝ) (s r a : List ℝ) :
    Step (scan u)
      ⟨(L.length:ℝ) :: 0 :: d :: (rows (L.map b) ++ s),[],r,a⟩
      ⟨((L.takeWhile (within v d)).length : ℝ) :: d ::
          (rows ((L.dropWhile (within v d)).map b) ++ s),[],
        rows ((L.takeWhile (within v d)).map b).reverse ++ r,a⟩
      (scanCost u * ((L.takeWhile (within v d)).length + 1)) := by
  simpa only [Part.counted,zero_add] using scan_loop hu L 0 d s r a

end Lumii.Localize.Peel
