import Lumii.Driver.Flow

/-! Closing a block at the end of one finite ROM, with bounds through halt. -/

open Lumii.PlaneCut.Ram Lumii.PlaneCut.Ram.Scan Lumii.PlaneCut.Ram.Rewrite
namespace Lumii.Driver

/-- Start with zeroed registers. At ROM exit only the four stacks matter. -/
def RunsOn (M : Machine) (u v : Stacks) (t b : ℕ) : Prop :=
  let start := u.store 0 (fun _ => 0)
  (∃ j ≤ t, ∀ i ≥ j, ∃ w, M.step^[i] start = v.store M.rom.length w) ∧
    ∀ i, (M.step^[i] start).width ≤ b

theorem Flow.machine {X : Type} {k : ℕ} {n : X → ℕ} {u v : Layout X}
    (hf : Flow k n u v) :
    ∃ (M : Machine) (c : ℕ), 0 < c ∧
      ∀ x, RunsOn M (u x []) (v x []) (c * (n x + 1)^k) (c * (n x + 1)) := by
  obtain ⟨p,c,hp⟩ := hf
  let M : Machine := ⟨p.code 0 p.size⟩
  have fit : M.Fits 0 (p.code 0 p.size) := M.fits_rom
  have len : M.rom.length = p.size := p.length 0 p.size
  refine ⟨M,c+1,Nat.succ_pos _,fun x => ?_⟩
  obtain ⟨w,hr⟩ := hp x [] fit (fun _ => 0)
  rw [← len] at hr
  have halt : M.step ((v x []).store M.rom.length w) = (v x []).store M.rom.length w := by
    simp only [Device.step,Quad.store,mem,List.getElem?_eq_none le_rfl]
  obtain ⟨j,hj,he,hw⟩ := hr.extend halt
  exact ⟨⟨j,hj.trans (Nat.mul_le_mul_right _ (Nat.le_succ c)),fun i hi => ⟨w,he i hi⟩⟩,
    fun i => (hw i).trans (Nat.mul_le_mul_right _ (Nat.le_succ c))⟩

theorem RunsOn.deterministic {M : Machine} {u v w : Stacks} {t b t' b' : ℕ}
    (h : RunsOn M u v t b) (g : RunsOn M u w t' b') : v = w := by
  obtain ⟨j,_,hj⟩ := h.1
  obtain ⟨k,_,hk⟩ := g.1
  obtain ⟨_,hv⟩ := hj (max j k) (le_max_left _ _)
  obtain ⟨_,hw⟩ := hk (max j k) (le_max_right _ _)
  exact congrArg (fun s : Mem => (⟨s.data,s.tape 0,s.tape 1,s.tape 2⟩ : Stacks))
    (hv.symm.trans hw)

end Lumii.Driver
