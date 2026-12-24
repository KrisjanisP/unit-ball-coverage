import Lumii.PlaneCut.Reduce.SelectCost
import Lumii.PlaneCut.Weighted.Boundary
import Lumii.PlaneCut.Wall.Scans
import Lumii.PlaneCut.Ram.Bundle

/-!
One genuine split. Sort the projected keys for padding, keep the full
rows for boundary events and child scans, and feed the final rows of the
compressor directly to selection. Only the proof uses the builder's plan.
-/

namespace Lumii.PlaneCut
noncomputable section
open scoped Classical
open Reduce Input

namespace Input.Block

private def orderedList {α : Type} [LinearOrder α] (L : List α) :=
  Sort.run (fun x y => decide (x ≤ y)) L

private theorem orderedList_spec {α : Type} [LinearOrder α] (L : List α) (hn : L.Nodup) :
    (orderedList L).1 = (Listing.ofOrder α).enumerate ⟨L,hn⟩ ∧
      (orderedList L).2 ≤ L.length * Nat.clog 2 L.length := by
  have h := Sort.run_spec (fun x y : α => decide (x ≤ y)) L
  rw [← Multiset.coe_sort _ (· ≤ ·)] at h
  exact h

def padSorted (D : Block) : List Key × ℕ :=
  let r := @orderedList Key (LinearOrder.lift' Listing.keyTuple Listing.keyTuple_injective)
    (D.data.map Row.key)
  let k := D.data.length
  (r.1 ++ r.1.take (2^Nat.clog 2 k - k),r.2)

theorem padSorted_spec (D : Block) :
    D.padSorted.1 = pad D.keys ∧
      D.padSorted.2 ≤ D.data.length * Nat.clog 2 D.data.length := by
  have h := @orderedList_spec Key (LinearOrder.lift' Listing.keyTuple Listing.keyTuple_injective)
    (D.data.map Row.key) D.distinct
  rw [List.length_map] at h
  have he : (@orderedList Key (LinearOrder.lift' Listing.keyTuple Listing.keyTuple_injective)
      (D.data.map Row.key)).1 = Listing.enumerate D.keys := h.1
  simp only [padSorted,he,pad,keys_card]
  exact ⟨trivial,h.2⟩

end Input.Block

/-- The two contracts are proved for the concrete geometric table. -/
structure Program where
  family : Catalogue Key
  machine : Machine family
  param : Parameters family
  geometry : Geometric family
  correct : ∀ L, Trace.Patterns.Correct machine L

namespace Program
variable (P : Program)

def base := P.param.assemble Wall.drawing

theorem builds : Builds P.base := P.param.builds P.geometry (Wall.draws P.param)

structure Stage where
  answer : Answer
  children : List Direct.Cell
  spent : ℕ
  space : ℕ

/-- `s` counts features and children. Allow an ordinate for every boundary
read and returned point, a contact call for every edge-row pair, and a
complete child program and threshold per child-row pair. The first term
covers structural scans, packing and merges. -/
def splitTime (k s padCalls calls reads : ℕ) :=
  32*(s+1)*(k+1)*(Nat.clog 2 k+1) + padCalls + calls +
    (Ram.payExpr.code.length+Ram.Edge.ordinateWork+1)*reads +
    Ram.Edge.ordinateWork*s + (Ram.contactCap+Ram.Bundle.code.length+1)*(s*k)

/-- Keep the rows, all child lists, event and merge buffers, and pending
records. The reserve uses slots for fixed-size records. -/
def splitSlots (k s : ℕ) :=
  40*(s+1)*(k+1) + 54

def stage (D : Block) (c : Trapezoid) (b : ℝ) (acc : Answer) : Stage :=
  let k := D.data.length
  let pad := D.padSorted
  let r := P.machine.runPadded P.param.ρ (Nat.clog 2 k) pad.1
  let pick := Table.select c P.param.ρ P.param.j r.kept r.rows
  let H := pick.1
  let cuts := Direct.cuts H c
  let children := (Wall.drawing.pieces H c).map Direct.Cell.save
  let a := D.boundary b cuts acc
  let s := cuts.length + children.length
  let fixed := pick.2 + Wall.scanSize c H
  ⟨a.answer,children,
   r.spent + (fixed + splitTime k s pad.2 a.calls a.reads),
   r.space + (fixed + splitSlots k s)⟩

def other := Machine.pickCap P.param + Wall.scanCap P.base.t
def slope := 7000*(Sort.outputCap P.base+1)

private theorem split_le {k s q n u v r : ℕ} (hs : s ≤ q) (hn : n ≤ s)
    (hu : u ≤ k * Nat.clog 2 k) (hv : v ≤ n * Block.batchCap k) (hr : r ≤ n * (9*k)) :
    splitTime k s u v r ≤ 7000*(q+1)*(k+1)*(Nat.clog 2 k+1) ∧
      splitSlots k s ≤ 7000*(q+1)*(k+1) := by
  have hd : Nat.clog 2 (2*k) ≤ Nat.clog 2 k + 1 := by
    apply Nat.clog_le_of_le_pow
    rw [pow_succ',Nat.mul_le_mul_left_iff (by decide : 0 < 2)]
    exact Nat.le_pow_clog (by decide) k
  let a := (q+1)*(k+1)*(Nat.clog 2 k+1)
  have hs' : (s+1)*(k+1)*(Nat.clog 2 k+1) ≤ a := by unfold a; gcongr
  have hu' : u ≤ a := hu.trans (by
    unfold a
    exact Nat.mul_le_mul (by nlinarith) (by omega))
  have hv' : v ≤ 2*a := hv.trans (by
    unfold Block.batchCap a
    rw [← mul_assoc n, ← mul_assoc 2, ← mul_assoc 2]
    exact Nat.mul_le_mul (by nlinarith [Nat.mul_le_mul_right k (hn.trans hs)]) hd)
  have hr' : r ≤ 9*a := hr.trans (by
    have h : n*k ≤ (q+1)*(k+1) := Nat.mul_le_mul (by omega) (by omega)
    rw [mul_left_comm]
    exact Nat.mul_le_mul_left _ (h.trans (Nat.le_mul_of_pos_right _ (by omega))))
  have hsk : s*k ≤ a := (Nat.mul_le_mul (by omega : s ≤ q+1)
    (by omega : k ≤ k+1)).trans (Nat.le_mul_of_pos_right _ (by omega))
  have hsa : s ≤ a := by
    apply le_trans _ hs'
    apply le_trans _ (Nat.le_mul_of_pos_right _ (by omega))
    apply le_trans _ (Nat.le_mul_of_pos_right _ (by omega))
    omega
  constructor
  · unfold splitTime
    rw [Ram.pay_size,Ram.Edge.ordinateWork_eq,Ram.contactCap_eq,Ram.Bundle.code_length,
      mul_assoc 32,mul_assoc 32,mul_assoc 7000,mul_assoc 7000]
    unfold a at *
    omega
  · unfold splitSlots
    rw [mul_assoc 40,mul_assoc 7000]
    have hlen : (s+1)*(k+1) ≤ (q+1)*(k+1) := by gcongr
    have hpos : 0 < (q+1)*(k+1) := by positivity
    omega

theorem stage_spec {S : Finset Key} (hp : Positive S)
    {j : ℕ} {a : Cursor Trapezoid} (ha : a ∈ P.base.plan.level (P.base.start S) j)
    (large : ¬ (a.active.card : ℝ) ≤ a.bound / P.base.ρ)
    {D : Block} {w v : Weight} (h : D.Agrees w v) (hd : D.keys = a.active)
    (b : ℝ) (acc : Answer) :
    let z := P.stage D a.id b acc
    let k := a.active.card
    let r := P.machine.run P.base.ρ a.active
    z.answer = (P.base.plan.cuts a).foldl
      (fun r f => best r (f.search a.active w v b)) acc ∧
    z.children = (P.base.pieces (P.base.sample a) a.id).map Direct.Cell.save ∧
    z.spent ≤ r.spent + (P.other + P.slope*(k+1)*(Nat.clog 2 k+1)) ∧
    z.space ≤ r.space + (P.other + P.slope*(k+1)) := by
  have recd := Builder.level_record P.builds hp ha
  have hn : (0 : ℝ) < a.active.card :=
    lt_of_le_of_lt (by rw [recd.bound]; positivity) (lt_of_not_ge large)
  have hf := Finset.card_pos.mp (Nat.cast_pos.mp hn)
  have pos : Positive a.active := fun k hk =>
    hp _ (conflicts_subset (recd.active ▸ hk : k ∈ conflicts S (P.base.cell a.id)))
  let H := P.base.sample a
  have eq : H = a.id.choose (P.param.sketch a.active) P.param.ρ P.param.j := by
    rw [Trapezoid.choose,finiteMeet_eq]
    unfold H
    rw [Builder.sample,ite_eq_right large]
    rfl
  have hh : H.card ≤ P.base.t := by
    have hsum := (P.param.summary P.geometry a.id pos hf).2
    rw [eq,Trapezoid.choose,finiteMeet_eq]
    exact (Sketch.choose_spec hsum P.param.ratio P.param.power).2.1
  have hb := Wall.scanSize_le a.id H _ hh
  obtain ⟨e,hq⟩ := P.machine.chooseRows_spec P.param P.correct a.id a.active hf
  rw [← eq] at e
  unfold Machine.chooseRows at e hq
  dsimp only at e hq
  let L := Direct.cuts H a.id
  let U := (Wall.drawing.pieces H a.id).map Direct.Cell.save
  have hl : L.length + U.length ≤ Sort.outputCap P.base := by
    have := Sort.outputs_le P.builds hp ha
    simp only [Builder.plan,List.length_map] at this
    rw [← show (L.map Direct.Cut.feature).length = L.length from List.length_map _,
      Direct.cuts_spec]
    unfold U
    rw [List.length_map]
    exact this
  obtain ⟨hbnd,hr,hc⟩ := Block.boundary_spec h b L acc
  rw [hd,Direct.cuts_spec] at hbnd
  obtain ⟨ep,cp⟩ := D.padSorted_spec
  have hk : D.data.length = a.active.card := D.keys_card.symm.trans (congrArg Finset.card hd)
  obtain ⟨ht,hs⟩ := split_le hl (Nat.le_add_right _ _) cp hc hr
  rw [hk] at ht hs
  have hpad : P.machine.runPadded P.param.ρ (Nat.clog 2 D.data.length) D.padSorted.1 =
      P.machine.run P.param.ρ a.active := by rw [ep,hd,hk]; rfl
  simp only [stage,hpad,e]
  rw [hk]
  exact ⟨hbnd,rfl,Nat.add_le_add_left (Nat.add_le_add (Nat.add_le_add hq hb) ht) _,
    Nat.add_le_add_left (Nat.add_le_add (Nat.add_le_add hq hb) hs) _⟩

end Program
end
end Lumii.PlaneCut
