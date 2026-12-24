import Lumii.Driver.Decode
import Lumii.Driver.Composition

/-!
Fixed encoding and decoding blocks, independent of the planar routine.
The encoder saves eight words. The decoder takes constant time even if
the supplied point and score are not optimal.
-/

open Lumii.SphereChart Lumii.PlaneCut Lumii.PlaneCut.Ram
open Lumii.PlaneCut.Ram.Scan Lumii.PlaneCut.Ram.Rewrite

namespace Lumii.Driver
noncomputable section

private structure QueryInput where
  m : ℕ
  a : Fin m → Space
  b : Fin m → ℝ
  w : Fin m → ℝ
  p : Plane × ℝ

theorem query_link :
    ∃ (E D : Part) (C : ℕ), 0 < C ∧
      ∀ (n : ℕ) (a : Fin n → Space) (b w : Fin n → ℝ),
        let H := words (queryHeader a b w)
        let L := rows (queryRows a b w)
        let U := start () (fun i => (a i,b i,w i))
        E.Runs U ⟨H,L,[],[]⟩ (C*sortCost n) (C*(n+1)) ∧
        ∀ p : Plane × ℝ,
          let V : Stacks := ⟨words (Tangent.recover a b w (tipScale a b) p),[],[],[]⟩
          D.Runs ⟨words p ++ H,[],[],[]⟩ V C C ∧
          ∀ (P : Machine) (t s : ℕ),
            RunsOn P ⟨[],L,[],[]⟩ ⟨words p,[],[],[]⟩ t s →
            RunsOn (close ((E.seq (call P)).seq D)) U V (t+C*sortCost n) (s+C*(n+1)) := by
  obtain ⟨E,c,hE⟩ :=
    query_flow (X := QueryInput) (n := QueryInput.m) QueryInput.a QueryInput.b QueryInput.w
  obtain ⟨D,d,hD⟩ :=
    header (query_decode (X := QueryInput) (n := QueryInput.m)
      QueryInput.a QueryInput.b QueryInput.w QueryInput.p) (fun _ => ([] : List ℝ)) 0
  refine ⟨E,D,c+d+39,by omega,fun n a b w => ?_⟩
  let H := words (queryHeader a b w)
  let L := rows (queryRows a b w)
  let U := start () (fun i => (a i,b i,w i))
  have hsc : 1 ≤ sortCost n := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  have he : E.Runs U ⟨H,L,[],[]⟩ (c * sortCost n) (c * (n + 1)) := by
    have h := hE ⟨n,a,b,w,(0,0)⟩ []
    simp only [layout,frame,blank,tape,order,List.length_map,List.length_finRange,
      List.append_nil,List.length_nil,Nat.add_zero] at h
    exact h
  refine ⟨he.mono (Nat.mul_le_mul_right _ (by omega)) (Nat.mul_le_mul_right _ (by omega)),
    fun p => ?_⟩
  let V : Stacks := ⟨words (Tangent.recover a b w (tipScale a b) p),[],[],[]⟩
  have hd : D.Runs ⟨words p ++ H,[],[],[]⟩ V d d := by
    have h := hD ⟨n,a,b,w,p⟩ []
    simp only [words_prod,rows,len,List.append_nil,List.flatMap_nil,
      List.length_nil,pow_zero,Nat.mul_one,Nat.zero_add,Nat.add_zero] at h
    exact h
  have hH : H.length = 8 := by
    change (words (queryHeader a b w)).length = 8
    rw [words_length]
    rfl
  refine ⟨hd.mono (by omega) (by omega),fun P t s hp => ?_⟩
  have hc : (call P).Runs ⟨H,L,[],[]⟩ ⟨words p ++ H,[],[],[]⟩ (t+31) (s+H.length+31) :=
    hp.relocate H
  refine close_run (((he.join hc).join hd).mono ?_ ?_)
  · have h₁ := Nat.le_mul_of_pos_right (d+39) hsc
    rw [Nat.add_assoc c d 39,Nat.add_mul]
    omega
  · have h₁ : d+39 ≤ (d+39)*(n+1) := Nat.le_mul_of_pos_right (d+39) (Nat.succ_pos n)
    rw [Nat.add_assoc c d 39,Nat.add_mul]
    simp only [max_le_iff]
    omega

end
end Lumii.Driver
