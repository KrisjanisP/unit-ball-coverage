import Lumii.Driver.PortImage
import Lumii.Driver.PortSpan

/-!
Every stack run transfers to a finite array. The instruction list
and controller are independent of the width bound. The factor five
counts single-port transitions, not individual scalar operations.
-/

open Lumii.PlaneCut.Ram.Scan Lumii.PlaneCut.Ram.Rewrite

namespace Lumii.Driver.Addressed.Port
noncomputable section

variable {b t : ℕ} {M : Machine} {u v : Stacks}

theorem span_prefix (x : State)
    (h : ∀ i, let z := (step M)^[i] x
              z.Fits b ∧ (execute M z).Safe b) (j : ℕ) :
    ∃ n ≤ 5*j, Span M (image b x []) (image b ((step M)^[j] x) []) n := by
  induction j with
  | zero => exact ⟨0,Nat.zero_le _,Span.refl _ _⟩
  | succ j ih =>
    obtain ⟨n,hn,hs⟩ := ih
    obtain ⟨k,hk,hl⟩ := one_instruction M _ (h j).1 (h j).2
    rw [Function.iterate_succ_apply']
    exact ⟨n+k,by omega,hs.join hl⟩

def Runs (M : Machine) (u v : Stacks) (t b : ℕ) : Prop :=
  let init := u.store 0 (fun _ => 0)
  (∀ unused, (image b (load init unused) []).Represents init) ∧
  ∀ x : Port b, x.Represents init →
    (∃ j ≤ t, ∃ w, ((tick M)^[j] x).Represents (v.store M.rom.length w) ∧
      ∀ i ≥ j, (tick M)^[i] x = (tick M)^[j] x) ∧
    ∀ i, Safe M ((tick M)^[i] x)

theorem halt {x : Port b} {r : Reg} (h : x.Represents (v.store M.rom.length r)) :
    Safe M x ∧ tick M x = x := by
  have hp : x.ctl.pc = M.rom.length := congrArg Logical.pc h.2.2
  have hh : request M x.ctl = .hold := by
    simp only [request,hp,List.getElem?_eq_none le_rfl]
  exact ⟨⟨by simp [h.1],h.2.1,by rw [hh]; trivial⟩,by rw [tick,hh]; rfl⟩

/-- Every valid initial array works, and arbitrary values on all
unused cells give valid initial arrays. Every tick uses at most four
buffer words and requests at most one in-bounds data access. -/
theorem single_access (h : RunsOn M u v t b) : Runs M u v (5*t) b := by
  refine ⟨load_represents _ (h.2 0),?_⟩
  intro x hx
  obtain ⟨⟨j,hj,w,hd,_⟩,ha⟩ := simulate h x.extend hx.2.2
  obtain ⟨n,hn,hs⟩ := span_prefix x.extend ha j
  rw [image_extend x hx.1] at hs
  have ho : ((tick M)^[n] x).Represents (v.store M.rom.length w) := by
    rw [hs.1]
    exact image_represents (ha j).1 hd
  obtain ⟨safe,fixed⟩ := halt ho
  have hstop (i : ℕ) (hi : n ≤ i) : (tick M)^[i] x = (tick M)^[n] x := by
    rw [show i = i-n+n by omega,Function.iterate_add_apply]
    exact Function.iterate_fixed fixed _
  refine ⟨⟨n,by omega,w,ho,hstop⟩,fun i => ?_⟩
  rcases lt_or_ge i n with hi | hi
  · exact hs.2 i hi
  · rw [hstop i hi]
    exact safe

end
end Lumii.Driver.Addressed.Port
