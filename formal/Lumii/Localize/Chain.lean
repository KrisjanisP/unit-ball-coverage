import Lumii.Localize.Exchange
import Lumii.Localize.Decode

/-!
Sequential calls reuse the stopped file. The next accumulator depends on
the header read from that file, not on a supplied answer.
-/

open Lumii.SphereChart Lumii.Driver Lumii.Driver.Consensus
open Lumii.Driver.Addressed Lumii.Driver.Addressed.Primitive
open Flat.Exchange

namespace Lumii.Localize.Implicit

inductive Chain {n b : ℕ} (R : Flat.ROM) (p q : Fin n → Space) :
    List (List (Edge n)) → Winner 3 → Store b → Store b → ℕ → ℕ → Prop
  | done {a : Winner 3} {x y : Store b} {j : ℕ}
      (run : Call R (reportIn p q (PlaneCut.best a (0,0))) x y j) :
      Chain R p q [] a x y j (traffic (reportIn p q (PlaneCut.best a (0,0))) y)
  | cons {L : List (Edge n)} {U : List (List (Edge n))} {a : Winner 3}
      {x h y : Store b} {j t d : ℕ}
      (run : Call (Build.unitROM 1) (displacementRows p q L) x h j)
      (tail : Chain R p q U (PlaneCut.best a (decodeWinner (readback h))) h y t d) :
      Chain R p q (L :: U) a x y (j+t) (traffic (displacementRows p q L) h + d)

theorem chain_exists {n : ℕ} {R : Flat.ROM} {C : ℕ} (p q : Fin n → Space)
    (hl : ∀ L : List (Edge n), L.length ≤ 216*n →
      Flat.Runs (Build.unitROM 1) (localIn p q L) (localOut p q L)
        (23 * (C * (L.length+1)^3)) (C * (n+1)))
    (hr : ∀ z : Winner 3, report R p q z (23 * (C * (n+1)^2)) (C * (n+1)))
    (U : List (List (Edge n))) (hu : ∀ L ∈ U, L.length ≤ 216*n)
    (a : Winner 3) (x : Store (C * (n+1))) :
    ∃ y t d, Chain R p q U a x y t d ∧
      readback y = reportOut p q (PlaneCut.best (sweep 1 (shifts p q) (fun _ => 1) U a) (0,0)) ∧
      t ≤ 23 * (C * (bill 3 U + (n+1)^2)) ∧ d ≤ 8 * bill 1 U + 16 * (n+1) := by
  induction U generalizing a x with
  | nil =>
    let z := PlaneCut.best a (0,0)
    obtain ⟨y,j,run,hj,hy,hd⟩ := call_exists (u := reportIn p q z) (v := reportOut p q z)
      (hr z) x
    refine ⟨y,j,_,.done run,hy,?_,?_⟩
    · simpa only [bill,List.map_nil,List.sum_nil,Nat.zero_add] using hj
    · rw [hd]
      exact (report_size p q z).trans (Nat.le_add_left _ _)
  | cons L U ih =>
    obtain ⟨h,j,run,hj,hh,hsize⟩ := call_exists (hl L (hu L List.mem_cons_self)) x
    rw [← displacementRows_eq] at run
    obtain ⟨y,t,d,tail,hy,ht,hd⟩ := ih (fun K hk => hu K (List.mem_cons_of_mem _ hk))
      (PlaneCut.best a (decodeWinner (readback h))) h
    refine ⟨y,_,_,.cons run tail,?_,?_,?_⟩
    · rw [hh,decode_local] at hy
      exact hy
    · change j + t ≤ 23 * (C * ((L.length+1)^3 + bill 3 U + (n+1)^2))
      rw [Nat.add_assoc, Nat.mul_add C, Nat.mul_add 23]
      exact Nat.add_le_add hj ht
    · change traffic (displacementRows p q L) h + d ≤
        8 * ((L.length+1)^1 + bill 1 U) + 16 * (n+1)
      rw [displacementRows_eq, hsize, pow_one, Nat.mul_add 8, Nat.add_assoc (8 * _)]
      exact Nat.add_le_add (local_size p q L) hd

theorem chain_unique {n b : ℕ} {R : Flat.ROM} {p q : Fin n → Space}
    {U : List (List (Edge n))} {a : Winner 3} {x y y' : Store b} {t d t' d' : ℕ}
    (h : Chain R p q U a x y t d) (h' : Chain R p q U a x y' t' d') :
    y = y' ∧ t = t' ∧ d = d' := by
  induction h generalizing y' t' d' with
  | done run =>
    cases h' with
    | done run' =>
      obtain ⟨rfl,rfl⟩ := call_unique run run'
      exact ⟨rfl,rfl,rfl⟩
  | cons run tail ih =>
    cases h' with
    | cons run' tail' =>
      obtain ⟨rfl,rfl⟩ := call_unique run run'
      obtain ⟨rfl,rfl,rfl⟩ := ih tail'
      exact ⟨rfl,rfl,rfl⟩

end Lumii.Localize.Implicit
