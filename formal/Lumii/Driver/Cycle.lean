import Lumii.Driver.Timed

/-! A counted fold whose body may consult the entire input on every call. -/

open Lumii.PlaneCut.Ram Lumii.PlaneCut.Ram.Rewrite

namespace Lumii.Driver

variable {X A B H : Type} [Pack A] [Pack B] [Pack H] {I : X → Type} {k : ℕ}

theorem cycle_loop {T S : ℕ → ℕ} (ht : ∀ i, 0 < T i)
    (L : (x : X) → List (I x)) (a : X → A) (b : (x : X) → I x → B)
    (h : X → H) (step : (x : X) → H → I x → H)
    (p : Part) (c : ℕ)
    (hp : ∀ (t : ℝ × (Σ x, H × I x)) (s : List ℝ),
      p.Runs
        ⟨t.1 :: ↑((L t.2.1).map (b t.2.1)).length ::
          (words (a t.2.1,t.2.2.1,b t.2.1 t.2.2.2) ++ s),rows ((L t.2.1).map (b t.2.1)),[],[]⟩
        ⟨t.1 :: ↑((L t.2.1).map (b t.2.1)).length ::
          (words (a t.2.1,step t.2.1 t.2.2.1 t.2.2.2) ++ s),rows ((L t.2.1).map (b t.2.1)),[],[]⟩
        (c * T ((L t.2.1).map (b t.2.1)).length)
        (S ((L t.2.1).map (b t.2.1)).length + c * (((L t.2.1).map (b t.2.1)).length+1) + s.length)) :
    ∃ W : ℕ, ∀ x s, p.times.Runs
      (Part.counted (L x).length
        (frame (a x,h x) ((L x).map (b x)) (rows ((L x).map (b x)) ++ s)))
      (frame (a x,(L x).foldl (step x) (h x)) ((L x).map (b x)) s)
      (W * (T (L x).length * ((L x).length+1))) (S (L x).length + W * ((L x).length+1) + s.length) := by
  let W := 22 + width (A × H) + Part.countGate.size + width B + width B + c
  refine ⟨W,fun x s => ?_⟩
  let n := (L x).length
  have cost : Part.countGate.size + c * T n ≤ W * T n := by
    have := Nat.le_mul_of_pos_right Part.countGate.size (ht n)
    have hw := Nat.mul_le_mul_right (T n)
      (show Part.countGate.size + c ≤ W by unfold W; omega)
    rw [Nat.add_mul] at hw
    omega
  have space : 22 + width (A × H) + Part.countGate.size + width B * n + width B * n +
      c * (n+1) ≤ W * (n+1) := by
    simp only [W,Nat.add_mul,Nat.mul_succ]
    omega
  -- The complete input stays on its tape. Only the copy above s shrinks.
  let stack (l : List (I x)) (z : H) :=
    frame (a x,z) ((L x).map (b x)) (rows (l.map (b x)) ++ s)
  have guard (l : List (I x)) (z : H) (hl : l.length ≤ n) :
      21 + (stack l z).size + Part.countGate.size ≤ S n + W * (n+1) + s.length := by
    have := Nat.mul_le_mul_left (width B) hl
    simp only [stack,frame,Quad.size,List.length_cons,List.length_append,words_length,
      rows_length,List.length_map,List.length_nil]
    unfold n at space this ⊢
    omega
  have run (l : List (I x)) (z : H) (hl : l.length ≤ n) :
      p.times.Runs (Part.counted l.length (stack l z))
        (frame (a x,l.foldl (step x) z) ((L x).map (b x)) s)
        (W * T n * (l.length+1)) (S n + W * (n+1) + s.length) := by
    induction l generalizing z with
    | nil =>
      refine (Part.zero_times p (stack [] z)).mono ?_ (guard [] z hl)
      rw [List.length_nil,Nat.zero_add,Nat.mul_one]
      omega
    | cons i l ih =>
      have hl' : l.length ≤ n := by simp only [List.length_cons] at hl; omega
      have body : p.Runs (Part.counted l.length (stack (i::l) z))
          (Part.counted l.length (stack l (step x z i)))
          (c * T n) (S n + c * (n+1) + (rows (l.map (b x)) ++ s).length) := by
        simpa only [Part.counted,stack,frame,n,List.length_map,words_prod,
          List.map_cons,rows,List.flatMap_cons,List.append_assoc] using
          hp (l.length,⟨x,z,i⟩) (rows (l.map (b x)) ++ s)
      have tail := ih (step x z i) hl'
      refine (Part.succ_times l.length body tail).mono ?_
        (max_le (guard _ _ hl) (max_le ?_ le_rfl))
      · rw [List.length_cons,Nat.mul_succ _ (l.length+1)]
        omega
      · rw [List.length_append,rows_length,List.length_map]
        have := Nat.mul_le_mul_left (width B) hl'
        omega
  simpa only [← Nat.mul_assoc,n] using run (L x) (h x) le_rfl

theorem cycleWith {T S : ℕ → ℕ} (ht : ∀ i, 0 < T i)
    (L : (x : X) → List (I x)) (a : X → A) (b : (x : X) → I x → B)
    (h : X → H) (step : (x : X) → H → I x → H)
    (hc : Evaluates T S (fun t : Σ x, H × I x => (a t.1,t.2.1,b t.1 t.2.2))
      (fun t => (L t.1).map (b t.1)) (fun t => step t.1 t.2.1 t.2.2)) :
    Timed (fun n => T n * (n+1)) S (fun x => (L x).length)
      (fun x s => Part.counted (L x).length
        (frame (a x,h x) ((L x).map (b x)) (rows ((L x).map (b x)) ++ s)))
      (fun x s => frame (a x,(L x).foldl (step x) (h x)) ((L x).map (b x)) s) := by
  -- Move the decremented counter inside the frame for the duration of the call.
  let Z := ℝ × (Σ x, H × I x)
  let R (t : Z) := (L t.2.1).map (b t.2.1)
  let u (t : Z) := (a t.2.1,t.2.2.1,b t.2.1 t.2.2.2)
  let v (t : Z) := (a t.2.1,step t.2.1 t.2.2.1 t.2.2.2)
  have mid : Evaluates T S (fun t : Z => (t.1,u t)) R (fun t => (t.1,v t)) := by
    have i := Circuit.refl (fun t : Z => (t.1,u t))
    have j := Circuit.refl (fun t : Z => ((t.1,u t),(v t).2))
    exact ((hc.pull (fun t : Z => t.2)).before i.snd ht).after
      (j.fst.fst.pair (j.fst.snd.fst.pair j.snd)) ht
  have i := Circuit.refl (fun t : Z => (t.1,((R t).length : ℝ),u t))
  have j := Circuit.refl (fun t : Z => (((R t).length : ℝ),t.1,v t))
  have ht0 : ∀ n, (n+1)^0 ≤ T n := fun i => by rw [pow_zero]; exact Nat.succ_le_of_lt (ht i)
  have enter := (header (i.snd.fst.pair (i.fst.pair i.snd.snd)) R 0).timed S ht0
  have leave := (header (j.snd.fst.pair (j.fst.pair j.snd.snd)) R 0).timed S ht0
  unfold Evaluates layout frame at mid
  simp only [words_prod,words_real,List.cons_append,List.nil_append] at enter mid leave
  obtain ⟨p,c,hp⟩ := enter.seq (mid.seq leave)
  exact ⟨p.times,cycle_loop ht L a b h step p c hp⟩

theorem cycle (L : (x : X) → List (I x)) (a : X → A) (b : (x : X) → I x → B)
    (h : X → H) (step : (x : X) → H → I x → H)
    (hc : Computes k (fun t : Σ x, H × I x => (a t.1,t.2.1,b t.1 t.2.2))
      (fun t => (L t.1).map (b t.1)) (fun t => step t.1 t.2.1 t.2.2)) :
    Flow (k+1) (fun x => (L x).length)
      (fun x s => Part.counted (L x).length
        (frame (a x,h x) ((L x).map (b x)) (rows ((L x).map (b x)) ++ s)))
      (fun x s => frame (a x,(L x).foldl (step x) (h x)) ((L x).map (b x)) s) := by
  apply Timed.power
  simp only [pow_succ]
  exact cycleWith (T := fun i => (i+1)^k) (fun i => by positivity) L a b h step
    (Flow.timed hc _ (fun _ => le_rfl))

end Lumii.Driver
