import Lumii.Localize.Chain
import Lumii.Localize.Volume
import Lumii.Localize.AddressedSearch
import Lumii.Localize.AddressUnique

/-!
The addressed walk supplies the windows for a chain of local calls and a
final partner scan. The calls reuse one store. Sorting, table construction
and the walk still have structural charges, not a compiled flat controller.
-/

open Lumii.SphereChart Lumii.Driver Lumii.Driver.Consensus
open Lumii.Driver.Addressed Lumii.Driver.Addressed.Primitive
open Flat.Exchange
namespace Lumii.Localize.Implicit.Addressed
noncomputable section
open scoped Classical

theorem sequential_search :
    ∃ (R : Flat.ROM) (A C : ℕ), 0 < A ∧ 0 < C ∧ ∀ {n : ℕ} (p q : Fin n → Space),
      Separated p → Separated q →
      ∃ B : Fin n → Space,
        (∀ i k, B i k ≤ q i k ∧ q i k ≤ B i k + 1) ∧
        (∀ i j k, B i k < B j k → B i k + 1 < B j k) ∧ Function.Injective B ∧
        (∀ k, (ordered (fun i => q i k) (List.finRange n)).map (fun i => (i,B i k)) =
          greedy (fun i => q i k) (List.finRange n)) ∧
        let J := List.finRange 3
        let U := online p B
        let z := solve p q U
        let M := contacts p q z.1
        Walk p J (tables B [] J) (initial n) U
          (events p B [] J (startList n)) (live p B [] J (startList n)) ∧
        MatchingAt p q z.1 M ∧ z.2 = (M.card:ℝ) ∧ MatchingOpt p q M.card ∧
        (∀ i, (partner p q z.1 i = 0 ↔ ∀ j, (i,j) ∉ M) ∧
          ∀ j, partner p q z.1 i = (j.val:ℝ) + 1 ↔ (i,j) ∈ M) ∧
        ∀ x : Store (A*(n+1)), ∃ y t d, Chain R p q U (0,-1) x y t d ∧
          readback y = reportOut p q z ∧ decodeWinner (readback y) = z ∧
          d ≤ 128*n^2 + 16*(n+1) ∧
          sorting n + work B [] J + events p B [] J (startList n) + t + d ≤
            C * budget p q ∧
          n + 1 + slots (tables B [] J) + peak B [] J + live p B [] J (startList n) +
            4*(A*(n+1)) + 25 ≤ C*(n+1) := by
  obtain ⟨R,A,hA,hw⟩ := common_width
  obtain ⟨_,H,_,hs⟩ := Addressed.search
  obtain ⟨K,_,hk⟩ := batches_bill
  refine ⟨R,A,H + 23*A*(K+1) + 4*A + 200,hA,by omega,fun {n} p q hp hq => ?_⟩
  obtain ⟨B,hc,hg,hi,ho,walk,hm,hz,hopt,hp',_,_,_,_,_,_,_,htop,hspace⟩ := hs p q hp hq
  refine ⟨B,hc,hg,hi,ho,walk,hm,hz,hopt,hp',fun x => ?_⟩
  obtain ⟨hl,hr⟩ := hw p q
  obtain ⟨y,t,d,run,hy,ht,hd⟩ :=
    chain_exists p q hl hr (online p B) (root_cost p B hg).2.2 (0,-1) x
  have htraffic : d ≤ 128*n^2 + 16*(n+1) := by
    have hv := online_volume p B hi hg
    omega
  refine ⟨y,t,d,run,hy,?_,htraffic,?_,?_⟩
  · rw [hy,decode_report]
    rfl
  · have hbase : (n+1)^2 ≤ budget p q :=
      (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans (Nat.le_add_right _ _)
    have hsmall : n^2 + count (shifts p q) ≤ budget p q := by
      refine Nat.add_le_add_right ((Nat.pow_le_pow_left (Nat.le_succ n) 2).trans ?_) _
      exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    have hlinear := (show n+1 ≤ (n+1)^2 by nlinarith).trans hbase
    have hbill : bill 3 (online p B) + (n+1)^2 ≤ (K+1) * budget p q := by
      rw [(perm_properties (online_perm p B hg)).1,Nat.succ_mul]
      exact Nat.add_le_add ((hk p q B hc hi).trans (Nat.mul_le_mul_left K hsmall)) hbase
    have htime := ht.trans (Nat.mul_le_mul_left 23 (Nat.mul_le_mul_left A hbill))
    rw [Nat.add_mul _ 200,Nat.add_mul _ (4*A),Nat.add_mul H,
      Nat.mul_assoc (23*A),Nat.mul_assoc 23]
    omega
  · rw [Nat.add_mul _ 200,Nat.add_mul _ (4*A),Nat.add_mul H,Nat.mul_assoc 4 A]
    omega

theorem sequential_unique {n b : ℕ} {R : Flat.ROM} {p q B : Fin n → Space}
    {U U' : List (List (Edge n))} {k s k' s' : ℕ}
    {x y y' : Store b} {t d t' d' : ℕ}
    (w : Walk p (List.finRange 3) (tables B [] (List.finRange 3)) (initial n) U k s)
    (w' : Walk p (List.finRange 3) (tables B [] (List.finRange 3)) (initial n) U' k' s')
    (h : Chain R p q U (0,-1) x y t d) (h' : Chain R p q U' (0,-1) x y' t' d') :
    U = U' ∧ y = y' ∧ t = t' ∧ d = d' := by
  obtain rfl := walk_unique w w'
  exact ⟨rfl,chain_unique h h'⟩

end
end Lumii.Localize.Implicit.Addressed
