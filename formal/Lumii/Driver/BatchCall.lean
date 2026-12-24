import Lumii.Driver.Batch
import Lumii.Driver.Interface
import Lumii.Driver.SiteCircuit

namespace Lumii.Driver

/-- Call a quadratic routine on the same words, saving the batch count
under its header so that even empty batches can be restored. -/
theorem Computes.onBatches {X A B H : Type} [Pack A] [Pack B] [Pack H]
    {n : X → ℕ} {a : X → A} {m : ℕ} {b : (x : X) → Fin (n x) → Fin m → B} {h : X → H}
    (hr : Computes 2 a (fun x => ((List.finRange (n x)) ×ˢ (List.finRange m)).map
      (fun p => b x p.1 p.2)) h) :
    Computes 2 a (tape (order n) b) h := by
  let L := tape (order n) b
  let F := fun x => ((List.finRange (n x)) ×ˢ (List.finRange m)).map (fun p => b x p.1 p.2)
  have mid : Flow 2 n (fun x s => layout a F x ((n x : ℝ) :: s))
      (fun x s => layout h F x ((n x : ℝ) :: s)) := by
    change Computes 2 a F h at hr
    obtain ⟨p,c,hp⟩ := hr
    refine ⟨p,c * (m+1)^2 + 1,fun x s => ?_⟩
    have hb : len F x + 1 ≤ (m+1) * (n x+1) := by
      simp only [len,F,List.length_map,List.length_product,List.length_finRange]
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_succ, Nat.mul_comm m]
      omega
    refine (hp x ((n x : ℝ) :: s)).mono ?_ ?_
    · have ht := Nat.mul_le_mul_left c (Nat.pow_le_pow_left hb 2)
      rw [mul_pow, ← Nat.mul_assoc] at ht
      exact ht.trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
    · have hm : m+1 ≤ (m+1)^2 := by rw [sq]; exact Nat.le_mul_of_pos_right _ (by omega)
      have hs := Nat.mul_le_mul_left c (hb.trans (Nat.mul_le_mul_right _ hm))
      rw [← Nat.mul_assoc] at hs
      rw [List.length_cons, Nat.add_mul, Nat.one_mul]
      omega
  let view := fun x => ((n x : ℝ),a x)
  have i := Circuit.refl view
  have pre := header ((i.fst.mul (Circuit.natConst view m)).pair (i.snd.pair i.fst)) L 2
  have j := Circuit.refl (fun x => ((n x : ℝ) * (m : ℝ),h x,(n x : ℝ)))
  have post := header (j.snd.snd.pair j.snd.fst) L 2
  unfold Computes
  rw [show len (tape (order n) b) = n by funext x; simp [len,order]]
  refine Flow.seq ?_ (mid.seq ?_)
  · apply pre.congr <;> simp [view,L,F,len,layout,frame,tape,order,rows_batch,List.length_product]
  · apply post.congr <;> simp [L,F,len,layout,frame,tape,order,rows_batch,List.length_product]

end Lumii.Driver
