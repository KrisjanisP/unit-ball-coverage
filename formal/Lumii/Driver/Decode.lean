import Lumii.Driver.TangentTape
import Lumii.Tangent.Transfer

/-! Decode the planar answer with the eight words saved at the call site. -/

open Lumii.SphereChart Lumii.CapTransfer Lumii.SphereDepth Lumii.PlaneCut
open Lumii.PlaneCut.Ram Lumii.PlaneCut.Ram.Rewrite

namespace Lumii.Driver
noncomputable section

theorem query_decode {X : Type} {n : X → ℕ} (a : (x : X) → Fin (n x) → Space)
    (b w : (x : X) → Fin (n x) → ℝ) (p : X → Plane × ℝ) :
    Circuit (fun x => (p x,queryHeader (a x) (b x) (w x)))
      (fun x => Tangent.recover (a x) (b x) (w x) (tipScale (a x) (b x)) (p x)) := by
  let view := fun x => (p x,queryHeader (a x) (b x) (w x))
  have i := Circuit.refl view
  have h := i.snd.fst
  have d := h.snd.fst
  have three : Circuit view (fun _ => (3 : ℝ)) :=
    (Circuit.natConst view 3).congr fun _ => by norm_num
  have v := (three.mul d).plane (Circuit.zero view)
  have z := ((i.fst.fst.norm.le d).cond i.fst.fst (i.fst.fst.vsub v)).lift
  have score := h.snd.snd.fst.add (i.fst.snd.sub h.snd.snd.snd.fst)
  have north := Circuit.north view
  have winner := (z.pair score).best (north.pair h.snd.snd.snd.snd)
  exact ((i.snd.snd.vsub north).reflectSymm winner.fst).pair winner.snd

end
end Lumii.Driver
