import Lumii.Localize.Visit
import Lumii.Localize.Greedy
import Lumii.Localize.LeafRuns
import Lumii.Driver.Partners

/-!
Instance-sensitive matching on normalized clouds. `search` combines
structural traversal bounds with actual primitive runs for local
placements and the final scan. These are separate calls. The trie
construction, cursor addressing and orchestration are not a flat ROM.
-/

open Lumii.SphereChart Lumii.Driver Lumii.Driver.Consensus
open Lumii.Driver.Addressed Lumii.Driver.Addressed.Primitive
namespace Lumii.Localize.Implicit
noncomputable section
open scoped Classical

variable {n : ℕ}

def report (R : Flat.ROM) (p q : Fin n → Space) (z : Winner 3) (t b : ℕ) :=
  Flat.Runs R (start z (fun i => ((p i,q i),(i.val:ℝ))))
    ⟨words z,(List.finRange n).map (partner p q z.1),[],[]⟩ t b

theorem rescan :
    ∃ (R : Flat.ROM) (C : ℕ), 0 < C ∧ ∀ {n : ℕ} (p q : Fin n → Space) (z : Winner 3),
      report R p q z (23 * (C * (n+1)^2)) (C * (n+1)) := by
  let X := Σ n : ℕ, (Fin n → Space) × (Fin n → Space) × Winner 3
  obtain ⟨M,C,hC,h⟩ := (partner_table (n := fun x : X => x.1) (fun x => x.2.1)
    (fun x => x.2.2.1) (fun x => x.2.2.2)).machine
  refine ⟨Flat.flatten (Primitive.compile M),C,hC,fun {n} p q z => ?_⟩
  have hr := Flat.compiled (h ⟨n,p,q,z⟩)
  simpa only [report, start, layout, frame, tape, order, List.length_map,
    List.length_finRange, List.append_nil] using hr

def budget (p q : Fin n → Space) := overhead n + count (shifts p q)

private theorem base_le (p q : Fin n → Space) : (n+1)^2 ≤ budget p q :=
  (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans (Nat.le_add_right _ _)

private theorem sorts_le (p q : Fin n → Space) : sorting n ≤ 2 * budget p q := by
  have h : Nat.clog 2 n ≤ Nat.log 2 (n+2) + 1 := by
    rw [Nat.clog_le_iff_le_pow (by decide : 1 < 2)]
    exact (show n ≤ n+2 by omega).trans (Nat.lt_pow_succ_log_self (by decide) _).le
  refine (Nat.mul_le_mul (show n+1 ≤ (n+1)^2 by nlinarith)
    (show Nat.clog 2 n + 1 ≤ 2 * (Nat.log 2 (n+2) + 1) by omega)).trans ?_
  rw [mul_left_comm]
  exact Nat.mul_le_mul_left _ (Nat.le_add_right _ _)

/-- Structural units: sorting allowance, traversal events and peak
records, plus shared storage proportional to n. For the two machine
components t counts primitive instructions and b is the store parameter.
The resulting sums are for asymptotic accounting, not an instruction
count for a single linked program. -/
theorem search :
    ∃ (R : Flat.ROM) (C : ℕ), 0 < C ∧ ∀ {n : ℕ} (p q : Fin n → Space),
      Separated p → Separated q →
      ∃ B : Fin n → Space,
        (∀ i k, B i k ≤ q i k ∧ q i k ≤ B i k + 1) ∧
        (∀ i j k, B i k < B j k → B i k + 1 < B j k) ∧ Function.Injective B ∧
        (∀ k, (ordered (fun i => q i k) (List.finRange n)).map (fun i => (i,B i k)) =
          greedy (fun i => q i k) (List.finRange n)) ∧
        let U := online p B
        let a := sweep 1 (shifts p q) (fun _ => 1) U (0,-1)
        let z := PlaneCut.best a (0,0)
        let J := contacts p q z.1
        Visit p B [] (List.finRange 3) (startList n) U
          (events p B [] (List.finRange 3) (startList n))
          (live p B [] (List.finRange 3) (startList n)) ∧
        MatchingAt p q z.1 J ∧ z.2 = (J.card:ℝ) ∧ MatchingOpt p q J.card ∧
        (∀ i, (partner p q z.1 i = 0 ↔ ∀ j, (i,j) ∉ J) ∧
          ∀ j, partner p q z.1 i = (j.val:ℝ) + 1 ↔ (i,j) ∈ J) ∧
        count (shifts p q) ≤ n^2 * ((13^3*n)^2) ∧
        ∃ t b r s, LeafRuns p q U (0,-1) a t b ∧ report R p q z r s ∧
          sorting n + events p B [] (List.finRange 3) (startList n) + t + r ≤
            C * budget p q ∧
          n + 1 + live p B [] (List.finRange 3) (startList n) + b + s ≤ C * (n+1) := by
  obtain ⟨A,_,ha⟩ := batches_bill
  obtain ⟨D,_,hd⟩ := leaf_runs
  obtain ⟨R,E,_,he⟩ := rescan
  refine ⟨R,14000 + D*A + 216*D + 24*E, by omega,fun {n} p q hp hq => ?_⟩
  obtain ⟨B,hc,hg,hi,ho⟩ := greedy_separated q hq
  have hperm := online_perm p B hg
  obtain ⟨hm,hz,hopt⟩ := solve_spec p q B hp hq hc hi _ hperm
  refine ⟨B,hc,hg,hi,ho,visit_online p B hg,hm,hz,hopt,partner_spec hm,pair_count p q hp hq,?_⟩
  obtain ⟨_,_,hl⟩ := root_cost p B hg
  obtain ⟨t,b,run,ht,hb⟩ := hd p q (online p B) (216*n) hl (0,-1)
  refine ⟨t,b,_,_,run,he _ _ _,?_,?_⟩
  · have hsmall : n^2 + count (shifts p q) ≤ budget p q := by
      refine Nat.add_le_add_right ((Nat.pow_le_pow_left (Nat.le_succ n) 2).trans ?_) _
      exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    rw [(perm_properties hperm).1] at ht
    have htime := ht.trans (Nat.mul_le_mul_left D
      ((ha p q B hc hi).trans (Nat.mul_le_mul_left A hsmall)))
    have hr := Nat.mul_le_mul_left E (base_le p q)
    have htr := (traversal_cost p B hg).1.trans
      (Nat.mul_le_mul_left 286 (show overhead n ≤ budget p q from Nat.le_add_right _ _))
    have hs := sorts_le p q
    simp only [Nat.add_mul, Nat.mul_assoc]
    omega
  · have hmem := hb.trans (Nat.mul_le_mul_left D (show 216*n+1 ≤ 216*(n+1) by omega))
    rw [← Nat.mul_assoc, Nat.mul_comm D 216] at hmem
    have hs := (traversal_cost p B hg).2
    simp only [Nat.add_mul, Nat.mul_assoc] at hmem ⊢
    omega

end
end Lumii.Localize.Implicit
