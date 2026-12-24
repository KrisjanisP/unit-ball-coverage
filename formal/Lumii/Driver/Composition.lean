import Lumii.Driver.Run
import Lumii.Driver.Call

/-! Closing, relocating and composing machines with given cost bounds. -/

open Lumii.PlaneCut.Ram Lumii.PlaneCut.Ram.Scan Lumii.PlaneCut.Ram.Rewrite

namespace Lumii.Driver
noncomputable section

def close (p : Part) : Machine := ⟨p.code 0 p.size⟩

theorem close_run {p : Part} {x y : Stacks} {t b : ℕ} (h : p.Runs x y t b) :
    RunsOn (close p) x y t b := by
  have fit : (close p).Fits 0 (p.code 0 p.size) := (close p).fits_rom
  have len : (close p).rom.length = p.size := p.length 0 p.size
  obtain ⟨w, hr⟩ := h fit (fun _ => 0)
  rw [← len] at hr
  have halt : (close p).step (y.store (close p).rom.length w) =
      y.store (close p).rom.length w := by
    simp only [Device.step, Quad.store, mem, List.getElem?_eq_none le_rfl]
  obtain ⟨j, hj, he, hw⟩ := hr.extend halt
  exact ⟨⟨j, hj, fun i hi => ⟨w, he i hi⟩⟩, hw⟩

theorem RunsOn.relocate {M : Machine} {x y : Stacks} {t b : ℕ} (h : RunsOn M x y t b)
    (s : List ℝ) :
    (call M).Runs {x with data := x.data ++ s} {y with data := y.data ++ s}
      (t + 31) (b + s.length + 31) := by
  obtain ⟨⟨j, hj, he⟩, hw⟩ := h
  obtain ⟨v, hv⟩ := he t hj
  exact call_run M x y t b le_rfl ⟨t, le_rfl, hv, fun i _ => hw i⟩ s

theorem compose (P Q : Machine) :
    ∃ M : Machine, ∀ {x y z : Stacks} {t u b c : ℕ},
      RunsOn P x y t b → RunsOn Q y z u c → RunsOn M x z (t + u + 62) (max b c + 31) := by
  refine ⟨close ((call P).seq (call Q)), fun hP hQ => ?_⟩
  have hp := hP.relocate []
  have hq := hQ.relocate []
  simp only [List.append_nil, List.length_nil, Nat.add_zero] at hp hq
  refine close_run ((hp.join hq).mono ?_ ?_) <;> omega

end
end Lumii.Driver
