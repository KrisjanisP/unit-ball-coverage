import Lumii.PlaneCut.Ram.Dfs.Launch
import Lumii.PlaneCut.Ram.Dfs.Dispatch
import Lumii.PlaneCut.Ram.Dfs.Visit
import Lumii.PlaneCut.Ram.Dfs.Return

/-!
Concatenate the verified control code and two local routine bodies.
The branch targets are determined by the ratio and the two ROM lengths.
There are no calls to mathematical routines in this instruction set.
-/

namespace Lumii.PlaneCut.Ram.Dfs
noncomputable section
open Input Device Control Scan

def labels (ρ u : ℕ) : Labels :=
  let a := 217+2*ρ
  let v := a+35
  let r := v+5335
  let f := r+23
  ⟨a,f,f+u,v,r⟩

def link (ρ : ℕ) (leaf split : List Ins) : Machine :=
  let l := labels ρ leaf.length
  ⟨startup l ρ ++ (dispatch l ++ (visitCode l ++
    (resume l (l.split+split.length) ++ (leaf ++ split))))⟩

structure Wiring (M : Machine) (l : Labels) (ρ : ℕ) : Prop where
  start : M.Fits 0 (startup l ρ)
  drive : M.Fits l.call (dispatch l)
  visit : Visit M l
  return_ : M.Fits l.ret (resume l M.rom.length)

theorem link_length (ρ : ℕ) (leaf split : List Ins) :
    (link ρ leaf split).rom.length = 5610 + 2*ρ + leaf.length + split.length := by
  simp only [link,List.length_append,startup_length,dispatch_length,visit_length,resume_length]
  omega

theorem link_spec (ρ : ℕ) (leaf split : List Ins) :
    let M := link ρ leaf split
    let l := labels ρ leaf.length
    Wiring M l ρ ∧ M.Fits l.leaf leaf ∧ M.Fits l.split split := by
  let M := link ρ leaf split
  let l := labels ρ leaf.length
  have hl : M.rom.length = l.split+split.length := by
    rw [link_length]; dsimp only [l,labels]; omega
  have h : M.Fits 0 (startup l ρ ++ (dispatch l ++ (visitCode l ++
      (resume l M.rom.length ++ (leaf ++ split))))) := by
    rw [hl]; exact fits_rom M
  have hd := h.right
  rw [startup_length,zero_add] at hd
  have hv := hd.right
  rw [dispatch_length] at hv
  have hr := hv.right
  rw [visit_length] at hr
  have hf := hr.right
  rw [resume_length] at hf
  exact ⟨⟨h.left,hd.left,visit_wired hv.left,hr.left⟩,hf.left,hf.right⟩

theorem finish_eq {M : Machine} {l : Labels} {ρ : ℕ} (h : Wiring M l ρ)
    (v : Fin 15 → ℝ) (r : Answer) :
    M.output (M.step (back l.ret v r [])) = some r := by
  rw [exit_eq h.return_]
  have he : point (r.1 0) (r.1 1) = r.1 := (Direct.plane_eq_iff _ _).mpr ⟨rfl,rfl⟩
  simp only [output,back,ans,mem,le_refl,↓reduceIte,he,Prod.mk.eta]

end
end Lumii.PlaneCut.Ram.Dfs
