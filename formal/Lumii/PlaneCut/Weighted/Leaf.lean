import Lumii.PlaneCut.Weighted.Block
import Lumii.PlaneCut.Sort.Jobs
import Lumii.PlaneCut.Ram.Segment
import Lumii.PlaneCut.Ram.Probe

/-!
The leaf scans witnesses made from the active rows. Pair generation
visits all ordered pairs, including the diagonal.
-/

open Lumii.SphereChart Lumii.PlanarCandidates

namespace Lumii.PlaneCut.Input.Block
noncomputable section
open scoped Classical

def leafBill (k : ℕ) := 1000 * (2+k+2*k^2)^2

private def leafRaw (D : Block) : List Plane :=
  let K := D.data.map Row.key
  0 :: (K.map Ram.mark ++ K.flatMap fun k => K.flatMap (Ram.Pair.contacts k))

private theorem mem_leafRaw (D : Block) (x : Plane) :
    x ∈ D.leafRaw ↔ x ∈ witnesses D.keys := by
  have hk (k : Key) : k ∈ D.keys ↔ k ∈ D.data.map Row.key := Iff.rfl
  have hp (k l : Key) : x ∈ Direct.pair k l ↔ x ∈ pairPoints k l := by
    rw [← (Direct.pair_spec k l).2.1,List.mem_toFinset]
  simp only [leafRaw, Ram.mark_eq, Ram.Pair.contacts_eq, witnesses, List.mem_cons,
    List.mem_append, List.mem_map, List.mem_flatMap,
    hp, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_biUnion, hk]

local instance : DecidableEq Plane := Direct.planeDecEq

private def leafFilter (c : Trapezoid) (L : List Plane) : List Plane :=
  L.filter (Ram.Conflict.member c)

private def leafCmp (x y : Plane) : Bool :=
  decide (Listing.pointTuple x ≤ Listing.pointTuple y)

/-- In order: raw generation (including the key projection, all pair
calls, and list traversals), region checks, deduplication reserve,
merge comparisons, sort workspace, sorted list, and scoring. Include
the compiled row instructions and one reusable evaluation stack. -/
def leaf (D : Block) (c : Trapezoid) (b : ℝ) (acc : Answer) : Answer × ℕ :=
  let k := D.data.length
  let raw := D.leafRaw
  let filtered := leafFilter c raw
  let unique := filtered.dedup
  let sorted := Sort.run leafCmp unique
  (sorted.1.foldl (fun r x => best r (x, b + D.score x)) acc,
    1 + (2+Ram.markExpr.code.length)*k + (1+Ram.Pair.work)*k^2 + 3*raw.length +
       (1+Ram.Conflict.inside.code.length)*raw.length + (filtered.length+1)^2 +
       sorted.2 + Sort.buffers unique.length + sorted.1.length +
       (Ram.payExpr.code.length+1)*(sorted.1.length*(k+1)) + 54)

private theorem sorted_of_val {α : Type*} [LinearOrder α] (L : List α) (S : Finset α)
    (h : (↑L : Multiset α) = S.val) :
    (Sort.run (fun x y : α => decide (x ≤ y)) L).1 = (Listing.ofOrder α).enumerate S := by
  change _ = S.sort (· ≤ ·)
  rw [(Sort.run_spec _ _).1, ← Multiset.coe_sort L (· ≤ ·), h, Finset.sort_val]

private theorem leaf_sorted (D : Block) (c : Trapezoid) :
    (Sort.run leafCmp (leafFilter c D.leafRaw).dedup).1 =
      Listing.enumerate (leafPoints D.keys c.band.region) := by
  let L := (leafFilter c D.leafRaw).dedup
  let S := leafPoints D.keys c.band.region
  have he : (↑L : Multiset Plane) = S.val :=
    (Multiset.Nodup.ext (s := (↑L : Multiset Plane)) (List.nodup_dedup _) S.nodup).2 (by
      intro x
      simp only [L, S, Multiset.mem_coe, Finset.mem_val, List.mem_dedup, leafFilter,
        List.mem_filter, Ram.Conflict.member_iff, mem_leafRaw, leafPoints, Finset.mem_filter])
  exact @sorted_of_val Plane (LinearOrder.lift' Listing.pointTuple Listing.pointTuple_injective)
    L S he

private theorem flatMap_length_le {α β : Type*} (L : List α) (f : α → List β) (m : ℕ)
    (h : ∀ a, (f a).length ≤ m) : (L.flatMap f).length ≤ L.length * m := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simpa only [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul, one_mul,
      Nat.add_comm] using Nat.add_le_add (h a) ih

private theorem leafRaw_length (D : Block) :
    D.leafRaw.length ≤ 1 + D.data.length + 2 * D.data.length^2 := by
  let K := D.data.map Row.key
  have hp := flatMap_length_le K (fun k => K.flatMap (Ram.Pair.contacts k))
    (K.length * 2) fun k => flatMap_length_le K _ 2 fun l => by
      rw [Ram.Pair.contacts_eq]; exact (Direct.pair_spec k l).2.2
  have hK : K.length = D.data.length := List.length_map _
  simp only [leafRaw, List.length_cons, List.length_append, List.length_map]
  change D.data.length + (K.flatMap fun k => K.flatMap (Ram.Pair.contacts k)).length + 1 ≤ _
  rw [hK] at hp
  calc
    _ ≤ D.data.length + D.data.length * (D.data.length * 2) + 1 :=
      Nat.add_le_add_right (Nat.add_le_add_left hp _) _
    _ = _ := by ring

theorem leaf_spec {D : Block} {w v : Weight} (h : D.Agrees w v) (c : Trapezoid) (b : ℝ)
    (acc : Answer) :
    (D.leaf c b acc).1 = (Listing.enumerate (leafPoints D.keys c.band.region)).foldl
      (fun r x => best r (x, b + realScore D.keys w v x)) acc ∧
      (D.leaf c b acc).2 ≤ leafBill D.data.length := by
  constructor
  · simp only [leaf, leaf_sorted, h.score]
  · let k := D.data.length
    let N := 2+k+2*k^2
    let R := D.leafRaw
    let F := leafFilter c R
    let L := F.dedup
    let s := Sort.run leafCmp L
    change 1 + (2+Ram.markExpr.code.length)*k + (1+Ram.Pair.work)*k^2 + 3*R.length +
       (1+Ram.Conflict.inside.code.length)*R.length + (F.length+1)^2 +
       s.2 + Sort.buffers L.length + s.1.length +
       (Ram.payExpr.code.length+1)*(s.1.length*(k+1)) + 54 ≤ 1000*N^2
    rw [Ram.pay_size,Ram.mark_size,Ram.Pair.work_eq,Ram.Conflict.member_cost.1]
    have hraw : R.length + 1 ≤ N := by
      have hr : R.length ≤ 1+k+2*k^2 := leafRaw_length D
      dsimp only [N]
      omega
    have hfilter : F.length ≤ R.length := List.length_filter_le _ _
    have hunique : L.length ≤ F.length := (List.dedup_sublist F).length_le
    have hs := Sort.run_spec leafCmp L
    have hlen : s.1.length = L.length := by rw [show s.1 = _ from hs.1, List.length_mergeSort]
    have hc : Nat.clog 2 L.length ≤ L.length := Nat.clog_le_of_le_pow L.length.lt_two_pow_self.le
    have hn : L.length ≤ N := by omega
    have hcmp : s.2 ≤ N^2 := by
      rw [pow_two]
      exact hs.2.trans (Nat.mul_le_mul hn (hc.trans hn))
    have hd : (F.length+1)^2 ≤ N^2 := by
      rw [pow_two, pow_two]
      exact Nat.mul_le_mul (by omega) (by omega)
    have hrow : k+1 ≤ N := by dsimp only [N]; omega
    have hscore : s.1.length*(k+1) ≤ N^2 := by
      rw [pow_two]
      exact Nat.mul_le_mul (hlen.le.trans hn) hrow
    have hbuf := Sort.buffers_le L.length
    have hgen : 1+2*k+k^2 ≤ 2*N := by dsimp only [N]; omega
    have htwo : 2 ≤ N := by dsimp only [N]; omega
    have hsquare : 2*N ≤ N^2 := by
      rw [pow_two]
      exact Nat.mul_le_mul_right _ htwo
    omega

end
end Lumii.PlaneCut.Input.Block
