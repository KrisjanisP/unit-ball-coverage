import Lumii.Driver.Interface
import Lumii.Driver.Cycle
import Lumii.Driver.Tape

/-! Tabulate a linear-time call at each index, preserving the original tape. -/

open Lumii.PlaneCut.Ram Lumii.PlaneCut.Ram.Rewrite

namespace Lumii.Driver

theorem tabulate {X A B C : Type} [Pack A] [Pack B] [Pack C]
    {n : X → ℕ} {a : X → A} {b : (x : X) → Fin (n x) → B}
    {c : (x : X) → Fin (n x) → C}
    (hc : Computes 1 (fun t : Σ x, Fin (n x) => (a t.1,(t.2.val : ℝ)))
      (fun t => tape (order n) b t.1) (fun t => c t.1 t.2)) :
    Flow 2 n (layout a (tape (order n) b))
      (saved a (tape (order n) b) (tape (order n) c)) := by
  let V := tape (order n) b
  have hV (x : X) : (V x).length = n x := by simp [V,order]
  have h := Circuit.refl (fun x => (((V x).length : ℝ),a x))
  have init : Flow 2 n (layout a V)
      (fun x s => Part.counted (n x) (frame (a x) (V x) s)) := by
    refine (header (h.fst.pair h) V 2).congr hV ?_ ?_ <;> intros <;>
      simp [layout,frame,Part.counted,hV]
  apply init.seq
  -- The gate decrements the counter before the call. Use that value as the index.
  let Z := Σ x, Fin (n x)
  let R (t : Z) := V t.1
  have i := Circuit.refl (fun t : Z => ((t.2.val : ℝ),((R t).length : ℝ),a t.1))
  have j := Circuit.refl (fun t : Z => ((a t.1,(t.2.val : ℝ)),c t.1 t.2))
  have k := Circuit.refl (fun t : Z =>
    (((R t).length : ℝ),(t.2.val : ℝ),a t.1,c t.1 t.2))
  have enter := header (i.snd.fst.pair (i.snd.snd.pair i.fst)) R 1
  have mid := hc.after (j.fst.snd.pair (j.fst.fst.pair j.snd))
  have leave := header (k.snd.fst.pair (k.fst.pair k.snd.snd)) R 1
  unfold Computes layout frame at mid
  simp only [words_prod,words_real,List.cons_append,List.nil_append] at enter mid leave
  obtain ⟨p,d,hp⟩ := enter.seq (mid.seq leave)
  let W := 22 + width A + width B + Part.countGate.size + d
  refine ⟨p.times,W + width C,fun x s => ?_⟩
  have bound : 22 + width A + width B * n x + Part.countGate.size + d * (n x+1) ≤
      W * (n x+1) := by
    simp only [W,Nat.add_mul,Nat.mul_succ]
    omega
  let stack := frame (a x) (V x)
  have guard (r : List ℝ) : 21 + (stack r).size + Part.countGate.size ≤
      W * (n x+1) + r.length := by
    simp only [stack,frame,Quad.size,List.length_cons,List.length_append,words_length,
      rows_length,hV,List.length_nil]
    omega
  -- Calling in descending order puts each new row in front of the saved suffix.
  have run (m : ℕ) (hm : m ≤ n x) (r : List ℝ) :
      p.times.Runs (Part.counted m (stack r))
        (stack (rows ((List.finRange m).map (fun i => c x (Fin.castLE hm i))) ++ r))
        (W * (n x+1) * (m+1)) (W * (n x+1) + width C * m + r.length) := by
    induction m generalizing r with
    | zero =>
      refine (Part.zero_times p (stack r)).mono ?_ ?_
      · rw [Nat.zero_add,Nat.mul_one]
        omega
      · simpa only [Nat.mul_zero,Nat.add_zero] using guard r
    | succ m ih =>
      let u : Fin (n x) := ⟨m,hm⟩
      have body : p.Runs (Part.counted m (stack r))
          (Part.counted m (stack (words (c x u) ++ r)))
          (d * (n x+1)) (d * (n x+1) + r.length) := by
        simpa only [Part.counted,stack,frame,R,len,hV,pow_one,List.append_assoc,u]
          using hp ⟨x,u⟩ r
      have tail := ih (Nat.le_of_succ_le hm) (words (c x u) ++ r)
      rw [List.finRange_succ_last]
      simp only [List.map_append,List.map_map,List.map_cons,List.map_nil,rows,
        List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.append_assoc]
      refine (Part.succ_times m body tail).mono ?_ (max_le ?_ (max_le ?_ ?_))
      · rw [Nat.mul_succ _ (m+1)]
        omega
      · have := guard r
        omega
      · omega
      · rw [List.length_append,words_length,Nat.mul_succ (width C)]
        omega
  refine (run (n x) le_rfl s).mono ?_ ?_
  · rw [pow_two,← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
  · rw [Nat.add_mul W (width C),Nat.mul_succ (width C)]
    omega

end Lumii.Driver
