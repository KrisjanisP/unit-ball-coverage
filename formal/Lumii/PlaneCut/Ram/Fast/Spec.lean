import Lumii.PlaneCut.Ram.Fast.Base

/-!
Adding to the most recent group preserves each per-key sum on every
list. Sorting is needed for a different reason: one row per key.
-/

open Lumii.SphereChart
namespace Lumii.PlaneCut.Ram.Fast
noncomputable section
open Input Listing

private theorem mem_push (B : List Row) (x : Row) (k : Key) :
    k ∈ (push B x).map Row.key ↔ k = x.key ∨ k ∈ B.map Row.key := by
  cases B with
  | nil => simp [push]
  | cons s B =>
    by_cases h : x.key = s.key <;> simp [push,h,Row.accumulate]

private theorem mem_fold (X B : List Row) (k : Key) :
    k ∈ (X.foldl push B).map Row.key ↔ k ∈ X.map Row.key ∨ k ∈ B.map Row.key := by
  induction X generalizing B with
  | nil => simp
  | cons x X ih =>
    rw [List.foldl_cons,ih,mem_push,List.map_cons,List.mem_cons]
    tauto

private theorem sum_push (g : Row → ℝ)
    (hg : ∀ s x, g (s.accumulate x) = g x + g s) (k : Key) (B : List Row) (x : Row) :
    coefficient g (push B x) k = coefficient g (x :: B) k := by
  cases B with
  | nil => rfl
  | cons s B =>
    by_cases h : x.key = s.key
    · by_cases he : s.key = k <;>
        simp [push,h,coefficient,hg,show (s.accumulate x).key = s.key from rfl,he,add_assoc]
    · simp [push,h]

theorem collapse_sum (g : Row → ℝ) (hg : ∀ s x, g (s.accumulate x) = g x + g s)
    (X : List Row) (k : Key) : coefficient g (collapse X) k = coefficient g X k := by
  have fold (Y B : List Row) :
      coefficient g (Y.foldl push B) k = coefficient g Y k + coefficient g B k := by
    induction Y generalizing B with
    | nil => simp [coefficient]
    | cons x Y ih =>
      rw [List.foldl_cons,ih,sum_push g hg]
      simp only [coefficient,List.map_cons,List.sum_cons]
      ac_rfl
  have hr : coefficient g (collapse X) k = coefficient g (X.foldl push []) k :=
    ((List.reverse_perm _).map _).sum_eq
  rw [hr,fold]
  simp [coefficient]

private def desc (B : List Row) :=
  (B.map Row.key).Pairwise (fun a b => keyTuple b < keyTuple a)

private theorem desc_push (B : List Row) (x : Row) (hb : desc B)
    (hx : ∀ k ∈ B.map Row.key, keyTuple k ≤ keyTuple x.key) : desc (push B x) := by
  cases B with
  | nil => simp [push,desc]
  | cons s B =>
    by_cases he : x.key = s.key
    · simp only [push,he,ite_true,desc,List.map_cons,Row.accumulate]
      exact hb
    have hlt : keyTuple s.key < keyTuple x.key :=
      lt_of_le_of_ne (hx _ (by simp)) (fun e => he (keyTuple_injective e.symm))
    rw [push,ite_eq_right he,desc,List.map_cons,List.pairwise_cons]
    refine ⟨?_,hb⟩
    rw [desc,List.map_cons,List.pairwise_cons] at hb
    intro k hk
    rcases List.mem_cons.mp hk with rfl | hk
    · exact hlt
    · exact (hb.1 _ hk).trans hlt

private theorem desc_fold (X : List Row)
    (hs : X.Pairwise (fun x y => keyTuple x.key ≤ keyTuple y.key))
    (B : List Row) (hb : desc B)
    (hx : ∀ x ∈ X, ∀ k ∈ B.map Row.key, keyTuple k ≤ keyTuple x.key) :
    desc (X.foldl push B) := by
  induction X generalizing B with
  | nil => exact hb
  | cons x X ih =>
    obtain ⟨hle,ht⟩ := List.pairwise_cons.mp hs
    apply ih ht (push B x) (desc_push B x hb (hx x (by simp)))
    intro y hy k hk
    rcases (mem_push B x k).mp hk with rfl | hk
    · exact hle y hy
    · exact hx y (List.mem_cons_of_mem _ hy) k hk

theorem collapse_distinct (L : List Row) :
    ((collapse (ordered L)).map Row.key).Nodup := by
  have cmp (r s : Row) : rowLE r s = true ↔ keyTuple r.key ≤ keyTuple s.key :=
    decide_eq_true_iff
  have ht : ∀ a b c, rowLE a b = true → rowLE b c = true → rowLE a c = true :=
    fun a b c h h' => (cmp a c).mpr (((cmp a b).mp h).trans ((cmp b c).mp h'))
  have htot : ∀ a b, (rowLE a b || rowLE b a) = true := by
    intro a b
    rw [Bool.or_eq_true,cmp,cmp]
    exact le_total _ _
  have hs := List.pairwise_mergeSort ht htot (L.map Radius.square)
  have hd := desc_fold (ordered L) (hs.imp fun h => (cmp _ _).mp h) [] (by simp [desc])
    (by simp)
  rw [collapse,List.map_reverse,List.nodup_reverse]
  exact List.Pairwise.imp (fun h e => h.ne (congrArg keyTuple e.symm)) hd

def block (L : List Row) : Block := ⟨collapse (ordered L),collapse_distinct L⟩

theorem block_spec {α : Type*} (A : Finset α) (z : α → Plane) (r w v : α → ℝ)
    {L : List Row} (hl : L.Perm (rows A (fun i => (z i,r i)) w v)) :
    let k := fun i => (z i,r i^2)
    (block L).keys = A.image k ∧ (block L).Agrees (groupedWeight A k w) (groupedWeight A k v) := by
  let k := fun i => (z i,r i^2)
  have hs : (ordered L).Perm (rows A k w v) := by
    apply (List.mergeSort_perm _ _).trans
    simpa only [rows,List.map_map,Function.comp_def,Radius.square,k] using hl.map Radius.square
  constructor
  · rw [Block.keys_eq,← group_rows_keys A k w v,group_keys]
    ext u
    simp only [block,collapse,List.map_reverse,List.mem_toFinset,List.mem_reverse,mem_fold,
      (hs.map Row.key).mem_iff,List.map_nil,List.not_mem_nil,or_false]
  · have eq (g : Row → ℝ) (hg : ∀ s x, g (s.accumulate x) = g x + g s) (u : Key) :
        lookup g (block L).data u = groupedWeight A k (fun i => g ⟨k i,w i,v i⟩) u := by
      rw [lookup_eq_coefficient g _ _ (block L).distinct]
      exact (collapse_sum g hg (ordered L) u).trans
        (((hs.map _).sum_eq).trans (coefficient_rows A k w v g u))
    intro a ha
    obtain ⟨hw,hv⟩ := (block L).agrees_lookup a ha
    exact ⟨hw.trans (eq Row.inside (fun _ _ => rfl) _),
      hv.trans (eq Row.outside (fun _ _ => rfl) _)⟩

end
end Lumii.PlaneCut.Ram.Fast
