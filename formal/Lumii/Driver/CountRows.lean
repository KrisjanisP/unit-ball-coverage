import Lumii.Driver.Interface
import Lumii.PlaneCut.Ram.Pad.Count

open Lumii.PlaneCut Lumii.PlaneCut.Ram Lumii.PlaneCut.Ram.Rewrite

namespace Lumii.Driver

/-- Attach a length header to a raw planar tape, restoring its original order. -/
theorem count_rows : ∃ E : Part, ∀ L : List Input.Row,
    E.Runs ⟨[],rows L,[],[]⟩ ⟨[(L.length:ℝ)],rows L,[],[]⟩
      (40*(L.length+1)) (40*(L.length+1)) := by
  let drain : Part :=
    ⟨3,fun a z => [.pop 1 z,.push 0,.jump a],fun _ _ => rfl⟩
  refine ⟨Pad.count.seq drain,fun L => ?_⟩
  have hrows : rows L = flatten rowWords L := rfl
  have hc : Pad.count.Runs ⟨[],rows L,[],[]⟩
      ⟨[(L.length:ℝ)],[],(rows L).reverse,[]⟩
      (13*L.length+2) (36+5*L.length) := by
    simpa only [hrows,List.append_nil,List.length_nil,Nat.add_zero] using
      Pad.count_run L [] [] []
  have hd : drain.Runs ⟨[(L.length:ℝ)],[],(rows L).reverse,[]⟩
      ⟨[(L.length:ℝ)],rows L,[],[]⟩ (3*(rows L).length+1) (24+(rows L).length) := by
    intro M a z hf v
    change M.Fits a [.pop 1 z,.push 0,.jump a] at hf
    refine ⟨v,?_⟩
    simpa only [Quad.store,List.reverse_reverse,List.append_nil,List.length_reverse,
      List.length_cons,List.length_nil,Nat.add_zero] using
      Scan.drain_trip [] (rows L).reverse [] hf v [(L.length:ℝ)]
  have hlen : (rows L).length = 5*L.length := rows_length L
  exact (hc.join hd).mono (by rw [hlen]; omega) (by rw [hlen]; omega)

end Lumii.Driver
