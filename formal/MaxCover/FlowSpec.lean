import Lumii.Localize.Gather

/-! Symbolic controller traces. The stream and report tests take primitive
calls as hypotheses; the isolated transitions need no call assumptions. -/

open Lumii.SphereChart Lumii.Driver Lumii.Driver.Consensus
open Lumii.Driver.Addressed Lumii.Driver.Addressed.Primitive
open Flat.Exchange
open Lumii.Localize.Implicit Lumii.Localize.Implicit.Addressed
open Lumii.Localize.Implicit.Addressed.Flow

namespace MaxCover.FlowSpec

noncomputable section
open scoped Classical

private def origin : Fin 2 → Space := fun _ => 0
private def leftTag : Tag 2 := ((0,[0,0,0]),0)
private def rightTag (c : ℝ) : Tag 2 := ((0,[c,0,0]),1)

/-- Both directory entries share the two children of the prefix `[0,0]`. -/
private def sampleTable (c : ℝ) : Table :=
  ⟨#[(0,2),(0,2)], #[([0,0,0],0),([c,0,0],1)]⟩

private def cursorAt (k : ℕ) : Tree 2 := .leaf (some (((0,[0,0]),0),k))

private theorem key_left : key origin 2 leftTag.1 = 0 := by
  norm_num [key, value, origin, leftTag]

private theorem key_right_three : key origin 2 (rightTag 3).1 = 2 := by
  norm_num [key, value, origin, rightTag]

private theorem key_right_six : key origin 2 (rightTag 6).1 = 4 := by
  norm_num [key, value, origin, rightTag]

variable {b : ℕ}

section Windows
variable (R : Flat.ROM) (q : Fin 2 → Space) (z : Lumii.Localize.Winner 3) (x : Store b)

/-- Isolated transition test: the artificial queue `0,4` is too wide to
be a reachable carry (span strictly below `2`). The descent retains `4`. -/
theorem retained_overlap :
    let D := sampleTable 6
    let t := cursorAt 2
    let Q := [leftTag, rightTag 6]
    Step R origin q (.run [.loop 2 [] D [] t Q] z x)
      (.run [.gather 2 [] D [] 0 t Q []] z x) 1 0 0 ∧
    Step R origin q (.run [.gather 2 [] D [] 0 t Q []] z x)
      (.run [.enter [] [] Q, .loop 2 [] D [] t [rightTag 6]] z x) 3 0 0 := by
  intro D t Q
  constructor
  · rw [← key_left]
    exact Step.beginWindow (i := leftTag) rfl
  · have h := Step.descend (R := R) (p := origin) (q := q) (j := 2)
      (J := []) (D := D) (Ds := []) (a := 0) (t := t) (Q := Q) (rev := [])
      (S := []) (z := z) (x := x) (Or.inl rfl)
    norm_num [Q, List.dropWhile, key_left, key_right_six] at h
    exact h

/-- Once control returns to the suspended loop, the retained key `4`
forms a singleton window. After that child, the exhausted loop can
finish. These steps assume neither child call and work with any
incumbent and store at resumption. -/
theorem resume_overlap :
    let D := sampleTable 6
    let t := cursorAt 2
    let Q := [rightTag 6]
    Step R origin q (.run [.loop 2 [] D [] t Q] z x)
      (.run [.gather 2 [] D [] 4 t Q []] z x) 1 0 0 ∧
    Step R origin q (.run [.gather 2 [] D [] 4 t Q []] z x)
      (.run [.enter [] [] Q, .loop 2 [] D [] t []] z x) 2 0 0 ∧
    Step R origin q (.run [.loop 2 [] D [] t []] z x) (.run [] z x) 1 0 0 := by
  intro D t Q
  refine ⟨?_, ?_, Step.done rfl⟩
  · rw [← key_right_six]
    exact Step.beginWindow (i := rightTag 6) rfl
  · have h := Step.descend (R := R) (p := origin) (q := q) (j := 2)
      (J := []) (D := D) (Ds := []) (a := 4) (t := t) (Q := Q) (rev := [])
      (S := []) (z := z) (x := x) (Or.inl rfl)
    simpa [Q, List.dropWhile, key_right_six] using h

/-- Isolated transition test: the artificial queue `0,2` also exceeds
the strict span bound. Key `2` enters the child but is not retained. -/
theorem drop_at_two :
    let D := sampleTable 3
    let t := cursorAt 2
    let Q := [leftTag, rightTag 3]
    Step R origin q (.run [.loop 2 [] D [] t Q] z x)
      (.run [.gather 2 [] D [] 0 t Q []] z x) 1 0 0 ∧
    Step R origin q (.run [.gather 2 [] D [] 0 t Q []] z x)
      (.run [.enter [] [] Q, .loop 2 [] D [] t []] z x) 3 0 0 := by
  intro D t Q
  constructor
  · rw [← key_left]
    exact Step.beginWindow (i := leftTag) rfl
  · have h := Step.descend (R := R) (p := origin) (q := q) (j := 2)
      (J := []) (D := D) (Ds := []) (a := 0) (t := t) (Q := Q) (rev := [])
      (S := []) (z := z) (x := x) (Or.inl rfl)
    simpa [Q, List.dropWhile, key_left, key_right_three] using h

/-- The leaf at offset `1` probes the directory for key `4`. It is taken
at the closed upper endpoint of the window starting at `0`. -/
theorem take_at_four :
    let D := sampleTable 6
    Step R origin q (.run [.gather 2 [] D [] 0 (cursorAt 1) [] [leftTag]] z x)
      (.run [.gather 2 [] D [] 0 (cursorAt 2) [] [rightTag 6,leftTag]] z x) 1 0 0 := by
  intro D
  exact Step.take (i := rightTag 6) rfl (by rw [key_right_six, zero_add])

end Windows

/-! Last axis only. `start` builds the padded tournament for one parent
at offset zero. The two directory entries yield edges `(0,0)` and `(0,1)`.
No claim about reaching that parent from the other axes is needed. -/
section Stream

private def fresh (c : ℝ) : Addressed.Tree 2 :=
  Addressed.start origin 2 (Addressed.fetch (sampleTable c)) [((0,[0,0]),0)]

private def spent (c : ℝ) : Addressed.Tree 2 :=
  let next := pop (key origin 2) (Addressed.fetch (sampleTable c))
  next (next (fresh c))

private theorem spent_nodes (c : ℝ) : nodes (spent c) = 3 := by
  unfold spent
  simp only [nodes_pop]
  rfl

private theorem read_pair (c : ℝ) (hc : key origin 2 (rightTag c).1 ≤ 4) :
    Pull (key origin 2) (Addressed.fetch (sampleTable c)) (key origin 2 leftTag.1 + 4)
      (fresh c) [leftTag, rightTag c] (spent c) 4 := by
  refine Pull.step (k := 2) rfl (by rw [key_left]; norm_num) ?_
  exact Pull.step (k := 0) rfl (by rw [key_left, zero_add]; exact hc) (.done rfl)

variable (R : Flat.ROM) (q : Fin 2 → Space) (z : Lumii.Localize.Winner 3) (x : Store b)

private theorem pair_window (c : ℝ) (hc : key origin 2 (rightTag c).1 ≤ 4)
    (L : List (Tag 2))
    (drop : [leftTag, rightTag c].dropWhile (fun u => decide (key origin 2 u.1 ≤ 2)) = L) :
    Path R origin q (.run [.loop 2 [] (sampleTable c) [] (fresh c) []] z x)
      (.run [.enter [] [] [leftTag, rightTag c], .loop 2 [] (sampleTable c) [] (spent c) L] z x)
      8 0 0 12 2 := by
  have w := window_path (R := R) (q := q) (J := []) (Ds := []) (Q := []) (i := leftTag)
    rfl (read_pair c hc) [] z x
  simp only [List.nil_append, key_left, zero_add, drop] at w
  exact w

private theorem finish_loop (c : ℝ) :
    Path R origin q (.run [.loop 2 [] (sampleTable c) [] (spent c) []] z x)
      (.run [] z x) 1 0 0 12 2 := by
  refine .single (.done rfl) ?_ ?_ ?_ ?_ <;>
    norm_num [State.size, State.depth, Flow.load, Frame.size, spent_nodes]

/-- Keys `0,4`: the pair call leaves its stopped store `h` for the
singleton call. Both decoded outputs update the incumbent in order. -/
theorem stream_overlap {h y : Store b} {j k : ℕ}
    (h₁ : Call (Build.unitROM 1) (displacementRows origin q [(0,0),(0,1)]) x h j)
    (h₂ : Call (Build.unitROM 1) (displacementRows origin q [(0,1)]) h y k) :
    let z₁ := Lumii.PlaneCut.best z (decodeWinner (readback h))
    let z₂ := Lumii.PlaneCut.best z₁ (decodeWinner (readback y))
    Path R origin q (.run [.loop 2 [] (sampleTable 6) [] (fresh 6) []] z x)
      (.run [] z₂ y) 17 (j+k)
      (traffic (displacementRows origin q [(0,0),(0,1)]) h +
        traffic (displacementRows origin q [(0,1)]) y) 12 2 := by
  intro z₁ z₂
  let D := sampleTable 6
  let t := spent 6
  let L := [rightTag 6]
  have first := pair_window R q z x 6 key_right_six.le L (by
    norm_num [L, List.dropWhile, key_left, key_right_six])
  have call₁ : Path R origin q
      (.run [.enter [] [] [leftTag, rightTag 6], .loop 2 [] D [] t L] z x)
      (.run [.loop 2 [] D [] t L] z₁ h) 3 j
      (traffic (displacementRows origin q [(0,0),(0,1)]) h) 12 2 := by
    refine .single (.leaf ?_ h₁) ?_ ?_ ?_ ?_
    · simp [leftTag, rightTag]
    all_goals norm_num [State.size, State.depth, Flow.load, Frame.size, L, t, spent_nodes]
  have hf : Pull (key origin 2) (Addressed.fetch D) (key origin 2 (rightTag 6).1 + 4)
      t [] t 0 := .done rfl
  have second : Path R origin q (.run [.loop 2 [] D [] t L] z₁ h)
      (.run [.enter [] [] L, .loop 2 [] D [] t []] z₁ h) 3 0 0 12 2 := by
    have w := window_path (R := R) (q := q) (J := []) (Ds := []) (Q := L) (i := rightTag 6)
      rfl hf [] z₁ h
    norm_num [L, List.dropWhile, key_right_six, t, spent_nodes, Flow.load] at w
    exact w.mono (by decide) le_rfl
  have call₂ : Path R origin q (.run [.enter [] [] L, .loop 2 [] D [] t []] z₁ h)
      (.run [.loop 2 [] D [] t []] z₂ y) 2 k
      (traffic (displacementRows origin q [(0,1)]) y) 12 2 := by
    refine .single (.leaf ?_ h₂) ?_ ?_ ?_ ?_
    · simp [L, rightTag]
    all_goals norm_num [State.size, State.depth, Flow.load, Frame.size, L, t, spent_nodes]
  simpa only [Nat.zero_add, Nat.add_zero] using
    ((((first.join call₁).join second).join call₂).join (finish_loop R q z₂ y 6))

/-- Keys `0,2`: the first call receives both records. The emptied
carry and exhausted tournament then permit `done` without a second call. -/
theorem stream_drop {y : Store b} {j : ℕ}
    (h₁ : Call (Build.unitROM 1) (displacementRows origin q [(0,0),(0,1)]) x y j) :
    let z₁ := Lumii.PlaneCut.best z (decodeWinner (readback y))
    Path R origin q (.run [.loop 2 [] (sampleTable 3) [] (fresh 3) []] z x)
      (.run [] z₁ y) 12 j (traffic (displacementRows origin q [(0,0),(0,1)]) y) 12 2 := by
  intro z₁
  have first := pair_window R q z x 3 (by rw [key_right_three]; norm_num) [] (by
    norm_num [List.dropWhile, key_left, key_right_three])
  have call₁ : Path R origin q
      (.run [.enter [] [] [leftTag, rightTag 3], .loop 2 [] (sampleTable 3) [] (spent 3) []] z x)
      (.run [.loop 2 [] (sampleTable 3) [] (spent 3) []] z₁ y) 3 j
      (traffic (displacementRows origin q [(0,0),(0,1)]) y) 12 2 := by
    refine .single (.leaf ?_ h₁) ?_ ?_ ?_ ?_
    · simp [leftTag, rightTag]
    all_goals norm_num [State.size, State.depth, Flow.load, Frame.size, spent_nodes]
  simpa only [Nat.zero_add, Nat.add_zero] using
    ((first.join call₁).join (finish_loop R q z₁ y 3))

end Stream

section Empty
variable (R : Flat.ROM) (p q B : Fin 0 → Space) (x : Store b)

/-- With no initial records, the real directory stack takes just `enter`
and `done`. No child frame is pushed and the incumbent and store are unchanged. -/
theorem empty_to_report :
    Path R p q (.run [.enter [0,1,2] (tables B [] [0,1,2]) (initial 0)] (0,-1) x)
      (.run [] (0,-1) x) 4 0 0 7 1 := by
  let D := table B [] 0
  let Ds := tables B [0] [1,2]
  let t : Tree 0 := .branch none (.leaf none) (.leaf none)
  have he : Step R p q (.run [.enter [0,1,2] (tables B [] [0,1,2]) (initial 0)] (0,-1) x)
      (.run [.loop 0 [1,2] D Ds t []] (0,-1) x) 3 0 0 :=
    Step.enter (j := 0) (J := [1,2]) (D := D) (Ds := Ds) (U := [])
  have hd : Step R p q (.run [.loop 0 [1,2] D Ds t []] (0,-1) x)
      (.run [] (0,-1) x) 1 0 0 := Step.done rfl
  exact .cons (by change 1 ≤ 7; decide) (by change 1 ≤ 1; decide) he
    (.cons (by change 7 ≤ 7; decide) (by change 1 ≤ 1; decide) hd
      (.nil (by change 0 ≤ 7; decide) (by change 0 ≤ 1; decide)))

/-- The report is the only call required by the empty-input trace. -/
theorem empty_halt {y : Store b} {j : ℕ}
    (run : Call R (reportIn p q (Lumii.PlaneCut.best (0,-1) (0,0))) x y j) :
    Path R p q (.run [.enter [0,1,2] (tables B [] [0,1,2]) (initial 0)] (0,-1) x)
      (.halt y) 5 j (traffic (reportIn p q (Lumii.PlaneCut.best (0,-1) (0,0))) y) 7 1 := by
  have hr : Path R p q (.run [] (0,-1) x) (.halt y) 1 j
      (traffic (reportIn p q (Lumii.PlaneCut.best (0,-1) (0,0))) y) 7 1 :=
    .single (.report run) (by change 0 ≤ 7; decide) (by change 0 ≤ 1; decide)
      (by change 0 ≤ 7; decide) (by change 0 ≤ 1; decide)
  simpa only [Nat.zero_add] using (empty_to_report R p q B x).join hr

end Empty
end
end MaxCover.FlowSpec
