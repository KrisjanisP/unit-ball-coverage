import Lumii.Localize.AddressVisit
import Lumii.Localize.Unpaired

/-!
Structural accounting for the tables read by the addressed walk. Count
prefixes, directory entries and child records as slots, not scalar words.
The search uses three axes, so a prefix has at most three coordinates.
-/

open Lumii.SphereChart Lumii.Driver Lumii.Driver.Consensus
open Lumii.Driver.Addressed Lumii.Driver.Addressed.Primitive
namespace Lumii.Localize.Implicit.Addressed
noncomputable section
open scoped Classical

variable {n : ℕ} (B : Fin n → Space) (K J : Axes)

def slots (Ds : List Table) : ℕ :=
  (Ds.map fun D => D.dir.size + D.pool.size).sum

theorem slots_le : slots (tables B K J) ≤ 2 * n * J.length := by
  induction J generalizing K with
  | nil => simp [tables,slots]
  | cons j J ih =>
    obtain ⟨hd,hp⟩ := table_size B K j
    have h := ih (j :: K)
    unfold slots at h ⊢
    rw [tables,List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ]
    omega

/-- Charge `scan_work` at each level, then allow one scan of the distinct
parent headers for each raw directory entry in `Slice.build`. -/
def work (B : Fin n → Space) : Axes → Axes → ℕ
  | _, [] => 0
  | K, j :: J =>
    (n+1)^2 + ((prefixes B K).dedup.map (fun t =>
      (n+1) * (1 + 2 * (pick B K j t).length + (siblings B K j t).length))).sum +
      (n+1)^2 + work B (j :: K) J

theorem work_le : work B K J ≤ 6 * (n+1)^2 * J.length := by
  induction J generalizing K with
  | nil => simp [work]
  | cons j J ih =>
    have hs := scan_work B K j
    have h := ih (j :: K)
    rw [work,List.length_cons,Nat.mul_succ (6 * (n+1)^2) J.length]
    omega

/-- Keep both raw prefix lists and charge three entries per distinct
parent (deduplicated key, row and header). Count all picks and ordered
children together, even across different parents. -/
def scratch (j : Fin 3) : ℕ :=
  let parents := (prefixes B K).dedup
  (prefixes B K).length + (prefixes B (j :: K)).length + 3 * parents.length +
    (parents.map (fun t => (pick B K j t).length)).sum +
    (parents.map (fun t => (childrenList B K j t).length)).sum

theorem scratch_le (j : Fin 3) : scratch B K j ≤ 7 * (n+1) := by
  have hd := (List.dedup_sublist (prefixes B K)).length_le.trans_eq (prefixes_length B K)
  have hp := pick_total B K j
  have hs := siblings_total B K j
  simp only [scratch,prefixes_length,childrenList_eq]
  omega

def peak (B : Fin n → Space) : Axes → Axes → ℕ
  | _, [] => 0
  | K, j :: J => max (scratch B K j) (peak B (j :: K) J)

theorem peak_le : peak B K J ≤ 7 * (n+1) := by
  induction J generalizing K with
  | nil => exact Nat.zero_le _
  | cons j J ih =>
    rw [peak]
    exact max_le (scratch_le B K j) (ih (j :: K))

/-- Sorting, table preparation and walk events are structural allowances.
Only the separate leaf and report runs count primitive instructions and
store parameters. The traces and sums are specifications, not a single
compiled traversal or a guarantee of clearing every reusable buffer. -/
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
        let M := contacts p q z.1
        let J := List.finRange 3
        Walk p J (tables B [] J) (initial n) U
          (events p B [] J (startList n)) (live p B [] J (startList n)) ∧
        MatchingAt p q z.1 M ∧ z.2 = (M.card:ℝ) ∧ MatchingOpt p q M.card ∧
        (∀ i, (partner p q z.1 i = 0 ↔ ∀ j, (i,j) ∉ M) ∧
          ∀ j, partner p q z.1 i = (j.val:ℝ) + 1 ↔ (i,j) ∈ M) ∧
        count (shifts p q) ≤ n^2 * ((13^3*n)^2) ∧
        ∃ t b r s, LeafRuns p q U (0,-1) a t b ∧ report R p q z r s ∧
          sorting n + work B [] J + events p B [] J (startList n) + t + r ≤
            C * budget p q ∧
          n + 1 + slots (tables B [] J) + peak B [] J + live p B [] J (startList n) +
            b + s ≤ C * (n+1) := by
  obtain ⟨R,C,hC,h⟩ := Implicit.search
  refine ⟨R,C+18,by omega,fun {n} p q hp hq => ?_⟩
  obtain ⟨B,hc,hg,hi,ho,_,hm,hz,hopt,hp',hcount,t,b,r,s,hl,hr,ht,hb⟩ := h p q hp hq
  refine ⟨B,hc,hg,hi,ho,walk_online p B hi hg,hm,hz,hopt,hp',hcount,t,b,r,s,hl,hr,?_,?_⟩
  · have hbase : (n+1)^2 ≤ budget p q :=
      (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans (Nat.le_add_right _ _)
    have hw := work_le B [] (List.finRange 3)
    rw [List.length_finRange] at hw
    rw [Nat.add_mul C 18]
    omega
  · have hs := slots_le B [] (List.finRange 3)
    have hk := peak_le B [] (List.finRange 3)
    rw [List.length_finRange] at hs
    rw [Nat.add_mul C 18]
    omega

end
end Lumii.Localize.Implicit.Addressed
