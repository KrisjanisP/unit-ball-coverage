import Lumii.Localize.Unpaired

/-! Local probes and the final partner scan can use the same store width.
The size bounds count the external stacks, not the work of moving them. -/

open Lumii.SphereChart Lumii.Driver Lumii.Driver.Consensus
open Lumii.Driver.Addressed Lumii.Driver.Addressed.Primitive Lumii.PlaneCut.Ram.Rewrite
namespace Lumii.Localize.Implicit
noncomputable section

variable {n : ℕ}

def localIn (p q : Fin n → Space) (L : List (Edge n)) : Stacks :=
  start () (shifts p q ∘ L.get)

def localOut (p q : Fin n → Space) (L : List (Edge n)) : Stacks :=
  let z := probe 1 (shifts p q) (fun _ => 1) L
  finish z.1 z.2 (covered (shifts p q ∘ L.get) z.1)

def reportIn (p q : Fin n → Space) (z : Winner 3) : Stacks :=
  start z (fun i => ((p i,q i),(i.val:ℝ)))

def reportOut (p q : Fin n → Space) (z : Winner 3) : Stacks :=
  ⟨words z,(List.finRange n).map (partner p q z.1),[],[]⟩

theorem local_size (p q : Fin n → Space) (L : List (Edge n)) :
    (localIn p q L).size + (localOut p q L).size + 1 ≤ 8 * (L.length+1) := by
  have hl : (covered (shifts p q ∘ L.get)
      (probe 1 (shifts p q) (fun _ => 1) L).1).length ≤ L.length := by
    unfold covered
    exact (List.length_filter_le _ _).trans_eq List.length_finRange
  simp only [localIn,localOut,start,finish,Quad.size,List.length_append,List.length_ofFn,
    List.length_cons,List.length_nil,words_length,width_unit,rows_length,width_vec,
    List.length_map,List.length_finRange]
  omega

theorem report_size (p q : Fin n → Space) (z : Winner 3) :
    (reportIn p q z).size + (reportOut p q z).size + 1 ≤ 16 * (n+1) := by
  simp only [reportIn,reportOut,start,Quad.size,List.length_cons,List.length_nil,
    words_length,rows_length,width_prod,width_vec,width_real,List.length_map,List.length_finRange]
  omega

theorem common_width :
    ∃ (R : Flat.ROM) (C : ℕ), 0 < C ∧ ∀ {n : ℕ} (p q : Fin n → Space),
      (∀ L : List (Edge n), L.length ≤ 216*n →
        Flat.Runs (Build.unitROM 1) (localIn p q L) (localOut p q L)
          (23 * (C * (L.length+1)^3)) (C * (n+1))) ∧
      ∀ z : Winner 3, report R p q z (23 * (C * (n+1)^2)) (C * (n+1)) := by
  obtain ⟨A,_,ha⟩ := Build.unit_run 1
  let X := Σ n : ℕ, (Fin n → Space) × (Fin n → Space) × Winner 3
  obtain ⟨M,D,hD,hd⟩ := (partner_table (n := fun x : X => x.1) (fun x => x.2.1)
    (fun x => x.2.2.1) (fun x => x.2.2.2)).machine
  let C := 216*A + D
  have hA : A ≤ C := by omega
  have hDC : D ≤ C := by omega
  refine ⟨Flat.flatten (Primitive.compile M),C,hD.trans_le hDC,fun {n} p q => ⟨?_,?_⟩⟩
  · intro L hL
    obtain ⟨_,_,hr⟩ := ha L.length (shifts p q ∘ L.get)
    have hb : A * (L.length+1) ≤ C * (n+1) := by
      calc
        _ ≤ A * (216 * (n+1)) := Nat.mul_le_mul_left _ (by omega)
        _ = 216*A * (n+1) := by rw [← Nat.mul_assoc,Nat.mul_comm A]
        _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
    exact Flat.compiled (hr.mono (Nat.mul_le_mul_right _ hA) hb)
  · intro z
    have hr := Flat.compiled ((hd ⟨n,p,q,z⟩).mono
      (Nat.mul_le_mul_right _ hDC) (Nat.mul_le_mul_right _ hDC))
    simpa only [report,start,layout,frame,tape,order,List.length_map,
      List.length_finRange,List.append_nil] using hr

end
end Lumii.Localize.Implicit
