import Lumii.Driver.ReverseTape
import Lumii.Driver.ReverseDecode
import Lumii.Driver.CountRows
import Lumii.Driver.Composition

/-!
Preserve the two coordinates of a finite substitute for the pole under
one call on the lifted rows. Include the scan of the headerless tape.
-/

open Lumii.SphereChart Lumii.CapTransfer Lumii.PlaneCut Lumii.PlaneCut.Ram
open Lumii.PlaneCut.Ram.Scan Lumii.PlaneCut.Ram.Rewrite

namespace Lumii.Driver

theorem reverse_link :
    ∃ (E D : Part) (C : ℕ), 0 < C ∧
      ∀ (n : ℕ) (z : Fin n → Plane) (q w v : Fin n → ℝ), (∀ i, 0 < q i) →
        ∀ (p : Space × ℝ) (P : Machine) (t s : ℕ),
          RunsOn P (start () (liftedRows z q w v)) ⟨words p,[],[],[]⟩ t s →
          RunsOn (close ((E.seq (call P)).seq D)) ⟨[],rows (inputRows z q w v),[],[]⟩
            ⟨words (planarPointOfCap z q p.1,p.2),[],[],[]⟩ (t+C*(n+1)) (s+C*(n+1)) := by
  obtain ⟨A,hA⟩ := count_rows
  obtain ⟨B,c,hB⟩ := reverse_tape
  obtain ⟨D,d,hD⟩ := reverse_decode
  refine ⟨A.seq B,D,40+c+(d+33),by omega,fun n z q w v hq p P t s hp => ?_⟩
  have hl : (inputRows z q w v).length = n := by simp [inputRows]
  have h := hA (inputRows z q w v)
  rw [hl] at h
  have he := h.join (hB n z q w v hq)
  have hc := hp.relocate (words (farRight z q))
  have hs : (words (farRight z q)).length = 2 := words_length _
  rw [hs] at hc
  have hk : d+33 ≤ (d+33)*(n+1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos n)
  refine close_run (((he.join hc).join (hD n z q p)).mono ?_ ?_)
  · rw [Nat.add_mul,Nat.add_mul]
    omega
  · rw [Nat.add_mul,Nat.add_mul]
    simp only [max_le_iff]
    omega

end Lumii.Driver
