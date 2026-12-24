import Lumii.PlaneCut.Weighted.Ledger

/-!
Traverse the actual weighted lists. The loop never receives a weight
function or a plan. At each node it returns natural-number counters.
The proof couples the run with the plan majorants, preserving the exact
answer and taking the maximum of successive child reserves.
-/

namespace Lumii.PlaneCut
noncomputable section
open scoped Classical
open Input Trapezoid

structure Meter where
  answer : Answer
  spent : ℕ
  space : ℕ

namespace Meter

def Fits (x : Meter) (y : Tally) :=
  x.answer = y.answer ∧ (x.spent : ℝ) ≤ y.totalWork ∧ (x.space : ℝ) ≤ y.peakFrame

def append (x c : Meter) : Meter :=
  ⟨c.answer,x.spent+c.spent,max c.space x.space⟩

theorem Fits.append {x c : Meter} {y d : Tally} (h : x.Fits y) (hc : c.Fits d) :
    (x.append c).Fits (y.addChild d) := by
  simp only [Fits,Meter.append,Tally.addChild,Nat.cast_add,Nat.cast_max]
  exact ⟨hc.1,add_le_add h.2.1 hc.2.1,max_le_max hc.2.2 h.2.2⟩

theorem Fits.siblings {x : Meter} {y : Tally} (h : x.Fits y) {α : Type}
    (L : List α) (f : Answer → α → Meter) (g : Answer → α → Tally)
    (hc : ∀ i ∈ L, ∀ acc, (f acc i).Fits (g acc i)) :
    (L.foldl (fun r i => r.append (f r.answer i)) x).Fits
      (L.foldl (fun r i => r.addChild (g r.answer i)) y) := by
  induction L generalizing x y with
  | nil => exact h
  | cons i L ih =>
    apply ih
    · apply h.append
      rw [h.1]
      exact hc _ (by simp) _
    · exact fun a ha => hc _ (List.mem_cons_of_mem _ ha)

theorem Fits.parent {x : Meter} {y : Tally} (h : x.Fits y)
    {s : ℕ} {a : ℝ} (hs : (s : ℝ) ≤ a) :
    Fits { x with space := s+x.space } { y with peakFrame := a+y.peakFrame } :=
  ⟨h.1,h.2.1,by simpa only [Nat.cast_add] using add_le_add hs h.2.2⟩

end Meter

namespace Program

variable (P : Program)

def walk : ℕ → Block → Direct.Cell → ℝ → ℝ → Answer → Meter
  | 0, D, c, _, b, acc =>
    let r := D.leaf c.expand b acc
    ⟨r.1,1+r.2+D.data.length,1+r.2+D.data.length⟩
  | n+1, D, c, limit, b, acc =>
    let d := limit/P.param.ρ
    if (D.data.length : ℝ) ≤ d then
      let r := walk n D c d b acc
      ⟨r.answer,1+D.data.length+r.spent,1+r.space⟩
    else
      let z := P.stage D c.expand b acc
      let r : Meter := z.children.foldl (fun r u =>
        let next := D.scan u.expand
        r.append (walk n next.1 u d (b+next.2) r.answer)) ⟨z.answer,z.spent,0⟩
      { r with space := z.space+r.space }

variable {S : Finset Key} {w v : Weight}

private theorem level_next {j : ℕ} {a : Cursor Trapezoid}
    (ha : a ∈ P.base.plan.level (P.base.start S) j)
    {u : Cursor Trapezoid} (hu : u ∈ P.base.plan.children a) :
    u ∈ P.base.plan.level (P.base.start S) (j+1) :=
  List.mem_flatMap.mpr ⟨a,ha,hu⟩

theorem walk_spec (hp : Positive S) (hs : S.Nonempty)
    {n j : ℕ} (hj : j+n = Nat.log P.base.ρ S.card)
    {a : Cursor Trapezoid} (ha : a ∈ P.base.plan.level (P.base.start S) j)
    {D : Block} (h : D.Agrees w v) (hd : D.keys = a.active) (b : ℝ) (acc : Answer) :
    (P.walk n D (Direct.Cell.save a.id) a.bound b acc).Fits
      (runTally P.base w v P.work P.frame n a b acc) := by
  induction n generalizing j a D b acc with
  | zero =>
    have hload : P.base.plan.load S a = D.data.length :=
      (congrArg Finset.card (Builder.level_record P.builds hp ha).active.symm).trans
        ((congrArg Finset.card hd.symm).trans D.keys_card)
    simp only [Nat.add_zero] at hj
    subst j
    have hl := (Builder.schedule P.builds hp hs).leaf_load ha
    rw [hload,Nat.cast_lt] at hl
    obtain ⟨e,hc⟩ := Block.leaf_spec h a.id b acc
    rw [hd] at e
    have hk : D.data.length = a.active.card := D.keys_card.symm.trans (congrArg Finset.card hd)
    have hv : (D.leaf a.id b acc).2 ≤ Block.leafBill P.base.ρ := hc.trans (by
      unfold Block.leafBill
      gcongr)
    have hcost : ((1+(D.leaf a.id b acc).2+D.data.length : ℕ) : ℝ) ≤
        (1+Block.leafBill P.base.ρ+a.active.card : ℕ) := by
      rw [Nat.cast_le]
      omega
    obtain ⟨hw,hs'⟩ := P.base_allowance a
    rw [walk,runTally,Direct.Cell.expand_save]
    exact ⟨e,hcost.trans hw,hcost.trans hs'⟩
  | succ n ih =>
    have hj' : j+1+n = Nat.log P.base.ρ S.card := by omega
    have recd := Builder.level_record P.builds hp ha
    have hk : D.data.length = a.active.card := D.keys_card.symm.trans (congrArg Finset.card hd)
    have hnl : ¬ a.bound < P.base.ρ := by
      rw [leaf_iff P.builds hp hs (by omega) ha]
      omega
    have he : P.param.ρ = P.base.ρ := rfl
    rw [walk,runTally,Direct.Cell.expand_save]
    dsimp only
    rw [hk,he]
    split
    · rename_i hcarry
      have empty : P.base.sample a = ∅ := by rw [Builder.sample,ite_eq_left hcarry]
      have own : conflicts a.active (P.base.cell a.id) = a.active := by
        rw [recd.active,conflicts_nested (Set.Subset.refl _)]
      have hc : {a with bound := a.bound / P.base.ρ} ∈ P.base.plan.children a := by
        simp only [Builder.plan,empty,(P.builds.carry a.id).2,List.map_cons,List.map_nil,
          List.mem_singleton,Builder.descend,own]
      obtain ⟨eq,hw,hf⟩ := ih hj' (P.level_next ha hc) h hd b acc
      obtain ⟨h1,h2⟩ := P.base_allowance a
      have ht : ((1+a.active.card : ℕ) : ℝ) ≤ P.work a :=
        le_trans (Nat.cast_le.mpr (by omega)) h1
      have hs' : ((1 : ℕ) : ℝ) ≤ P.frame a := le_trans (Nat.cast_le.mpr (by omega)) h2
      refine ⟨eq,?_,?_⟩
      · simpa only [Nat.cast_add,Nat.cast_one] using add_le_add ht hw
      · simpa only [Nat.cast_add,Nat.cast_one] using add_le_add hs' (hf.trans (le_max_left _ 0))
    · rename_i hlarge
      obtain ⟨ea,ec,ht,hf⟩ := P.stage_spec hp ha hlarge h hd b acc
      obtain ⟨ht',hf'⟩ := P.split_allowance hnl hlarge ht hf
      have eq : a.id.choose (P.base.compress a.id a.active) P.base.ρ P.base.j = P.base.sample a := by
        rw [Trapezoid.choose,finiteMeet_eq,Builder.sample,ite_eq_right hlarge,Sketch.choose]
        rfl
      simp only [eq,ec,List.foldl_map,Direct.Cell.expand_save]
      apply Meter.Fits.parent _ hf'
      apply Meter.Fits.siblings (L := P.base.pieces (P.base.sample a) a.id)
        (f := fun r u => P.walk n (D.scan u).1 (Direct.Cell.save u)
          (a.bound / P.base.ρ) (b + (D.scan u).2) r)
        (g := fun r u => runTally P.base w v P.work P.frame n
          ⟨u,(u.scan a.active w v).1,a.bound / P.base.ρ⟩ (b+(u.scan a.active w v).2) r)
      · exact ⟨ea,ht',by simp⟩
      intro u hu r
      have hc : P.base.descend a u ∈ P.base.plan.children a := List.mem_map_of_mem hu
      have pos : Positive a.active := fun k hmem =>
        hp _ (conflicts_subset (recd.active ▸ hmem : k ∈ conflicts S (P.base.cell a.id)))
      obtain ⟨h',es⟩ := h.scan u
      rw [hd,scan_eq u _ _ _ pos] at es
      rw [scan_eq u _ _ _ pos]
      dsimp only
      rw [show (D.scan u).2 = _ from (Prod.mk.inj es).2]
      exact ih hj' (P.level_next ha hc) h' (Prod.mk.inj es).1 _ r

end Program
end
end Lumii.PlaneCut
