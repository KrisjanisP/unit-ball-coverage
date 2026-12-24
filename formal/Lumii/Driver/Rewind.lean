import Lumii.Driver.Build.Flow
import Lumii.Driver.Ports

/-! Return pass for a pair of fixed-width streams. -/

namespace Lumii.Driver
open Lumii.PlaneCut.Ram Lumii.PlaneCut.Ram.Rewrite

variable {X H C D : Type} [Pack H] [Pack C] [Pack D] {I : X → Type}

private theorem rows_reverse_cons (a : C) (l : List C) :
    rows (a :: l).reverse = rows l.reverse ++ words a := by
  simp only [rows,List.reverse_cons,List.flatMap_append,List.flatMap_cons,
    List.flatMap_nil,List.append_nil]

theorem rewind_loop (L : (x : X) → List (I x)) (h : X → H) (c : (x : X) → I x → C)
    (d : (x : X) → I x → D) (p : Part)
    (hp : ∀ z : ℝ × H × C × D, ∀ s,
      p.Runs ((ports (z.1, z.2.1) () z.2.2.1 z.2.2.2).join s)
        ((ports (z.1, z.2.1, z.2.2.2) z.2.2.1 () ()).join s)
        p.size (20 + ((ports (z.1, z.2.1) () z.2.2.1 z.2.2.2).join s).size + p.size)) :
    Build.Executes 1 (fun x => (L x).length)
      (fun x s => ⟨((L x).length:ℝ) :: (words (h x) ++ s), [],
        rows (((L x).map (c x)).reverse), rows (((L x).map (d x)).reverse)⟩)
      (fun x s => ⟨words (h x) ++ (rows ((L x).map (d x)) ++ s),
        rows ((L x).map (c x)), [], []⟩) p.times := by
  let K := 21 + width H + Part.countGate.size + p.size + width C + width D
  refine ⟨K,fun x s => ?_⟩
  have go (l : List (I x)) (s t : List ℝ) :
      p.times.Runs
        (Part.counted l.length ⟨words (h x) ++ s,t,rows (l.map (c x)),rows (l.map (d x))⟩)
        ⟨words (h x) ++ (rows (l.map (d x)).reverse ++ s),
          rows (l.map (c x)).reverse ++ t,[],[]⟩
        (K * (l.length + 1)) (K * (l.length + 1) + s.length + t.length) := by
    induction l generalizing s t with
    | nil =>
      refine (Part.zero_times p ⟨words (h x) ++ s,t,[],[]⟩).mono ?_ ?_
      · simp only [List.length_nil,Nat.zero_add,Nat.mul_one,K]
        omega
      · simp only [Quad.size,List.length_append,words_length,List.length_nil,
          Nat.zero_add,Nat.mul_one,K]
        omega
    | cons i l ih =>
      have hb := hp ((l.length:ℝ),h x,c x i,d x i)
        ⟨s,t,rows (l.map (c x)),rows (l.map (d x))⟩
      simp only [ports,Quad.join,words_prod,words_unit,words_real,List.append_assoc,
        List.cons_append,List.nil_append] at hb
      have ht := ih (words (d x i) ++ s) (words (c x i) ++ t)
      simp only [List.length_cons,List.map_cons,rows_reverse_cons,List.append_assoc]
      refine (Part.succ_times l.length
        (x := ⟨words (h x) ++ s,t,rows ((c x i)::l.map (c x)),rows ((d x i)::l.map (d x))⟩)
        (y := ⟨words (h x) ++ (words (d x i) ++ s),words (c x i) ++ t,
          rows (l.map (c x)),rows (l.map (d x))⟩) hb ht).mono ?_ ?_
      · rw [Nat.mul_succ K (l.length + 1)]
        unfold K
        omega
      · have hw := Nat.mul_le_mul_right l.length (show width C + width D ≤ K by unfold K; omega)
        rw [Nat.add_mul] at hw
        simp only [max_le_iff,Quad.size,List.length_append,List.length_cons,words_length,
          rows_length,List.length_map,Nat.mul_succ]
        unfold K at hw ⊢
        omega
  simpa only [List.map_reverse,List.reverse_reverse,List.length_reverse,List.append_nil,
    List.length_nil,Nat.add_zero,pow_one,Part.counted] using go (L x).reverse s []

/-- Restore both reversed streams in one counted pass, keeping the header
above the stream returned to the operand stack. -/
theorem rewind (L : (x : X) → List (I x)) (h : X → H) (c : (x : X) → I x → C)
    (d : (x : X) → I x → D) :
    Flow 1 (fun x => (L x).length)
      (fun x s => ⟨((L x).length:ℝ) :: (words (h x) ++ s), [],
        rows (((L x).map (c x)).reverse), rows (((L x).map (d x)).reverse)⟩)
      (fun x s => ⟨words (h x) ++ (rows ((L x).map (d x)) ++ s),
        rows ((L x).map (c x)), [], []⟩) := by
  have f := Circuit.refl (fun z : ℝ × H × C × D => ((z.1,z.2.1),(),z.2.2.1,z.2.2.2))
  have out := f.fst.fst.pair (f.fst.snd.pair f.snd.snd.snd)
  obtain ⟨p,hp⟩ := ports_run (out.pair (f.snd.snd.fst.pair (f.snd.fst.pair f.snd.fst)))
  exact (rewind_loop L h c d p hp).flow

end Lumii.Driver
