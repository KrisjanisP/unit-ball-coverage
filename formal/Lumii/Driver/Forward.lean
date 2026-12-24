import Lumii.Driver.Build.Flow
import Lumii.Driver.Ports

/-! A counted scan with a fixed header and accumulator. Read one record from each
input stack and push one record onto each output stack per iteration. -/

open Lumii.PlaneCut.Ram Lumii.PlaneCut.Ram.Rewrite

namespace Lumii.Driver

variable {X A H P B C D : Type} [Pack A] [Pack H] [Pack P] [Pack B] [Pack C] [Pack D]
  {I : X → Type}

private theorem rows_reverse_cons {A : Type} [Pack A] (a : A) (l : List A) :
    rows (a :: l).reverse = rows l.reverse ++ words a := by
  simp only [rows, List.reverse_cons, List.flatMap_append, List.flatMap_cons,
    List.flatMap_nil, List.append_nil]

theorem forward_loop (L : (x : X) → List (I x)) (a : X → A) (h : X → H)
    (p : (x : X) → I x → P) (b : (x : X) → I x → B)
    (c : (x : X) → I x → C) (d : (x : X) → I x → D)
    (step : (x : X) → H → I x → H) (q : Part)
    (hq : ∀ t : ℝ × (Σ x, H × I x), ∀ s,
      q.Runs
        ((ports (t.1, a t.2.1, t.2.2.1, p t.2.1 t.2.2.2) (b t.2.1 t.2.2.2) () ()).join s)
        ((ports (t.1, a t.2.1, step t.2.1 t.2.2.1 t.2.2.2) ()
          (c t.2.1 t.2.2.2) (d t.2.1 t.2.2.2)).join s)
        q.size
        (20 + ((ports (t.1, a t.2.1, t.2.2.1, p t.2.1 t.2.2.2)
          (b t.2.1 t.2.2.2) () ()).join s).size + q.size)) :
    Build.Executes 1 (fun x => (L x).length)
      (fun x s => ⟨((L x).length : ℝ) :: (words (a x, h x) ++ (rows ((L x).map (p x)) ++ s)),
        rows ((L x).map (b x)), [], []⟩)
      (fun x s => ⟨words (a x, (L x).foldl (step x) (h x)) ++ s, [],
        rows (((L x).map (c x)).reverse), rows (((L x).map (d x)).reverse)⟩) q.times := by
  let W := 21 + Part.countGate.size + q.size + width (A × H) + width P + width B + width C + width D
  refine ⟨W, fun x s => ?_⟩
  let stack (l : List (I x)) (z : H) (r u : List ℝ) : Stacks :=
    ⟨words (a x, z) ++ (rows (l.map (p x)) ++ s), rows (l.map (b x)), r, u⟩
  -- Charge accumulated output words separately from the unread records.
  have run (l : List (I x)) (z : H) (r u : List ℝ) :
      q.times.Runs (Part.counted l.length (stack l z r u))
        ⟨words (a x, l.foldl (step x) z) ++ s, [],
          rows (l.map (c x)).reverse ++ r, rows (l.map (d x)).reverse ++ u⟩
        (W * (l.length + 1)) (W * (l.length + 1) + s.length + r.length + u.length) := by
    induction l generalizing z r u with
    | nil =>
      refine (Part.zero_times q (stack [] z r u)).mono ?_ ?_
      · simp only [List.length_nil, Nat.zero_add, Nat.mul_one, W]
        omega
      · simp only [stack, Quad.size, List.length_append, words_length, rows_length,
          List.length_map, List.length_nil, Nat.mul_zero, Nat.zero_add, Nat.mul_one, W]
        omega
    | cons i l ih =>
      have body : q.Runs (Part.counted l.length (stack (i :: l) z r u))
          (Part.counted l.length (stack l (step x z i) (words (c x i) ++ r) (words (d x i) ++ u)))
          q.size (20 + (Part.counted l.length (stack (i :: l) z r u)).size + q.size) := by
        simpa only [Part.counted, stack, ports, Quad.join, words_prod, words_unit, words_real,
          List.map_cons, rows, List.flatMap_cons, List.cons_append, List.nil_append,
          List.append_assoc] using
          hq (l.length, ⟨x, z, i⟩) ⟨rows (l.map (p x)) ++ s, rows (l.map (b x)), r, u⟩
      have tail := ih (step x z i) (words (c x i) ++ r) (words (d x i) ++ u)
      simp only [List.length_cons, List.foldl_cons, List.map_cons, rows_reverse_cons,
        List.append_assoc]
      refine (Part.succ_times l.length body tail).mono ?_ ?_
      · rw [Nat.mul_succ W (l.length + 1)]
        unfold W
        omega
      · have unread : (width P + width B) * (l.length + 1) ≤ W * (l.length + 1) :=
          Nat.mul_le_mul_right _ (by unfold W; omega)
        rw [Nat.add_mul] at unread
        rw [Nat.mul_succ W (l.length + 1), Part.counted_size]
        simp only [stack, Quad.size, List.length_append, words_length,
          rows_length, List.length_map, List.length_cons, max_le_iff]
        unfold W at unread ⊢
        omega
  simpa only [pow_one, List.append_nil, List.length_nil, Nat.add_zero, Part.counted, stack]
    using run (L x) (h x) [] []

theorem forward (L : (x : X) → List (I x)) (a : X → A) (h : X → H)
    (p : (x : X) → I x → P) (b : (x : X) → I x → B)
    (c : (x : X) → I x → C) (d : (x : X) → I x → D)
    (step : (x : X) → H → I x → H)
    (hc : Circuit (fun t : Σ x, H × I x => (a t.1, t.2.1, p t.1 t.2.2, b t.1 t.2.2))
      (fun t => (step t.1 t.2.1 t.2.2, c t.1 t.2.2, d t.1 t.2.2))) :
    Flow 1 (fun x => (L x).length)
      (fun x s => ⟨((L x).length : ℝ) :: (words (a x, h x) ++ (rows ((L x).map (p x)) ++ s)),
        rows ((L x).map (b x)), [], []⟩)
      (fun x s => ⟨words (a x, (L x).foldl (step x) (h x)) ++ s, [],
        rows (((L x).map (c x)).reverse), rows (((L x).map (d x)).reverse)⟩) := by
  -- Copy the decremented counter and the fixed header through the body.
  have rule : Circuit
      (fun t : ℝ × (Σ x, H × I x) =>
        ((t.1, a t.2.1, t.2.2.1, p t.2.1 t.2.2.2), b t.2.1 t.2.2.2, (), ()))
      (fun t => ((t.1, a t.2.1, step t.2.1 t.2.2.1 t.2.2.2), (),
        c t.2.1 t.2.2.2, d t.2.1 t.2.2.2)) := by
    have input := Circuit.refl (fun t : ℝ × (Σ x, H × I x) =>
      ((t.1, a t.2.1, t.2.2.1, p t.2.1 t.2.2.2), b t.2.1 t.2.2.2, (), ()))
    have data := input.fst.snd.snd
    have args := input.fst.snd.fst.pair (data.fst.pair (data.snd.pair input.snd.fst))
    have out := args.trans (hc.pull Prod.snd)
    have header := input.fst.fst.pair (input.fst.snd.fst.pair out.fst)
    exact header.pair (input.snd.snd.fst.pair out.snd)
  obtain ⟨q, hq⟩ := ports_run rule
  exact (forward_loop L a h p b c d step q hq).flow

end Lumii.Driver
