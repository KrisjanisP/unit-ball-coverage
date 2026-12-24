import Lumii.Localize.Stream
import Lumii.Driver.Build.Ordered

/-!
Sequential calls on the actual displacements in each leaf. The time and
width bounds count only the calls, not packing or work between calls.
-/

open Lumii.SphereChart Lumii.Driver Lumii.Driver.Consensus Lumii.Driver.Addressed.Primitive
namespace Lumii.Localize.Implicit

inductive LeafRuns {n : ℕ} (p q : Fin n → Space) :
    List (List (Edge n)) → Winner 3 → Winner 3 → ℕ → ℕ → Prop
  | nil (a : Winner 3) : LeafRuns p q [] a a 0 0
  | cons {L : List (Edge n)} {U : List (List (Edge n))} {a z : Winner 3}
      {x : Space} {score : ℝ} {labels : List (Fin L.length)} {t b t' b' : ℕ}
      (run : Flat.Runs (Build.unitROM 1) (start () (shifts p q ∘ L.get))
        (finish x score labels) t b)
      (tail : LeafRuns p q U (PlaneCut.best a (x,score)) z t' b') :
      LeafRuns p q (L :: U) a z (t+t') (max b b')

theorem leaf_runs :
    ∃ C : ℕ, 0 < C ∧ ∀ {n : ℕ} (p q : Fin n → Space) (U : List (List (Edge n))) (m : ℕ),
      (∀ L ∈ U, L.length ≤ m) → ∀ a : Winner 3, ∃ t b,
        LeafRuns p q U a (sweep 1 (shifts p q) (fun _ => 1) U a) t b ∧
        t ≤ C * bill 3 U ∧ b ≤ C * (m+1) := by
  obtain ⟨C,hC,h⟩ := Build.unit_rom 1
  refine ⟨23*C,by positivity,fun {n} p q U m => ?_⟩
  induction U with
  | nil => exact fun _ a => ⟨0,0,.nil a,Nat.zero_le _,Nat.zero_le _⟩
  | cons L U ih =>
    intro hm a
    let z := probe 1 (shifts p q) (fun _ => 1) L
    obtain ⟨he,_,hr⟩ := h L.length (shifts p q ∘ L.get)
    rw [← he] at hr
    obtain ⟨t,b,htail,ht,hb⟩ := ih (fun Y hy => hm Y (List.mem_cons_of_mem _ hy))
      (PlaneCut.best a z)
    refine ⟨_,_,.cons hr htail,?_,max_le ?_ hb⟩
    · change 23 * (C * (L.length+1)^3) + t ≤ 23*C * ((L.length+1)^3 + bill 3 U)
      rw [Nat.mul_add, ← Nat.mul_assoc]
      exact Nat.add_le_add_left ht _
    · exact Nat.mul_le_mul (by omega) (Nat.add_le_add_right (hm L List.mem_cons_self) 1)

end Lumii.Localize.Implicit
