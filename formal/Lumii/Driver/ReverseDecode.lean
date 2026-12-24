import Lumii.Driver.CapMachine

open Lumii.SphereChart Lumii.CapTransfer Lumii.PlaneCut Lumii.PlaneCut.Ram
open Lumii.PlaneCut.Ram.Rewrite

namespace Lumii.Driver

/-- Decode a cap answer using the saved far point when the answer is the pole. -/
theorem reverse_decode : ∃ (D : Part) (C : ℕ),
    ∀ (n : ℕ) (z : Fin n → Plane) (q : Fin n → ℝ) (p : Space × ℝ),
      D.Runs ⟨words p ++ words (farRight z q),[],[],[]⟩
        ⟨words (planarPointOfCap z q p.1,p.2),[],[],[]⟩ C C := by
  classical
  let view := fun t : (Space × ℝ) × Plane => t
  let out := fun t : (Space × ℝ) × Plane =>
    (if t.1.1 ≠ north then project t.1.1 else t.2,t.1.2)
  have i := Circuit.refl view
  have u := i.fst.fst
  have hne : Test view (fun t => t.1.1 ≠ north) :=
    (u.vsub (Circuit.north view)).nonzero.congr fun _ => not_congr sub_eq_zero
  have den := (Circuit.one view).sub (u.coord 2)
  have hproj : Circuit view (fun t => project t.1.1) :=
    ((u.coord 0).div den).plane ((u.coord 1).div den)
  have hc : Circuit view out := (hne.cond hproj i.snd).pair i.fst.snd
  obtain ⟨D,C,hD⟩ := header hc (fun _ => ([] : List ℝ)) 0
  refine ⟨D,C,fun n z q p => ?_⟩
  have he : out (p,farRight z q) = (planarPointOfCap z q p.1,p.2) := by
    by_cases hn : p.1 = north <;> simp [out,planarPointOfCap,hn]
  simpa only [view,he,words_prod,rows,len,List.append_nil,List.flatMap_nil,
    List.length_nil,pow_zero,Nat.mul_one,Nat.zero_add,Nat.add_zero] using hD (p,farRight z q) []

end Lumii.Driver
