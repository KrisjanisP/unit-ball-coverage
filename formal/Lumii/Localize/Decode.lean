import Lumii.Localize.CommonWidth

/-! Read the common four-word result and stream displacements in edge order. -/

open Lumii.SphereChart Lumii.Driver Lumii.Driver.Consensus
open Lumii.Driver.Addressed Lumii.Driver.Addressed.Primitive Lumii.PlaneCut.Ram.Rewrite
namespace Lumii.Localize.Implicit
noncomputable section

variable {n : ℕ}

def decodeWinner (v : Stacks) : Winner 3 :=
  match v.data with
  | x :: y :: z :: score :: _ => (WithLp.toLp 2 ![x,y,z], score)
  | _ => (0, 0)

private theorem decode_data (u : Space) (s : ℝ) (l r a : List ℝ) :
    decodeWinner ⟨List.ofFn u.ofLp ++ [s], l, r, a⟩ = (u, s) := by
  simp only [decodeWinner, List.ofFn_succ, List.ofFn_zero, List.cons_append, List.nil_append]
  refine Prod.ext ?_ rfl
  ext i
  fin_cases i <;> rfl

theorem decode_local (p q : Fin n → Space) (L : List (Edge n)) :
    decodeWinner (localOut p q L) = probe 1 (shifts p q) (fun _ => 1) L := by
  unfold localOut finish
  exact decode_data _ _ _ _ _

theorem decode_report (p q : Fin n → Space) (z : Winner 3) :
    decodeWinner (reportOut p q z) = z := by
  obtain ⟨u, s⟩ := z
  unfold reportOut
  rw [words_prod, words_vec, words_real]
  exact decode_data _ _ _ _ _

def displacementRows (p q : Fin n → Space) (L : List (Edge n)) : Stacks :=
  ⟨[L.length], L.flatMap (fun e => words (shifts p q e)), [], []⟩

theorem displacementRows_eq (p q : Fin n → Space) (L : List (Edge n)) :
    displacementRows p q L = localIn p q L := by
  unfold displacementRows localIn start rows
  rw [words_unit, ← List.map_map, List.map_get_finRange, List.flatMap_map]

end
end Lumii.Localize.Implicit
