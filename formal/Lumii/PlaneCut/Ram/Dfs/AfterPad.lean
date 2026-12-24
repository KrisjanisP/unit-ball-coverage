import Lumii.PlaneCut.Ram.Pad
import Lumii.PlaneCut.Ram.Dfs.Linked

/-!
Save the numerical arguments before using any registers as scratch.
The split continuation receives the sorted and padded triples, the
height, both lengths, the cell and caller, and the original rows.
-/

namespace Lumii.PlaneCut.Ram.Dfs
noncomputable section
open Input Device Control Scan Direct Rewrite

def saveArgs : List Ins :=
  [.scalar (.load 14),.scalar (.load 13),.scalar (.load 12),.scalar (.load 11),
   .scalar (.load 10),.scalar (.load 9),.scalar (.load 8),.scalar (.load 7),
   .scalar (.load 6),.scalar (.load 5),.scalar (.load 4),.scalar (.load 3),
   .scalar (.load 2),.scalar (.load 1),.scalar (.load 0)]

def saved (ρ n : ℕ) (c : Cell) (d b : ℝ) (r : Answer) :=
  List.ofFn (arg c ρ n d b) ++ ans r

def padded (ρ n : ℕ) (D : Block) (c : Cell) (d b : ℝ) (r : Answer) (S : List ℝ) : Stacks :=
  let k := D.data.length
  let h := Nat.clog 2 k
  ⟨(h:ℝ)::((2^h:ℕ):ℝ)::(k:ℝ)::saved ρ n c d b r,
    flatten Pad.key3 D.padSorted.1,[],flatten rowWords D.data ++ S⟩

def front (a z : ℕ) := saveArgs ++ Pad.part.code (a+saveArgs.length) z

def frontFactor := Pad.factor+38

theorem front_trip {M : Machine} {a z : ℕ} (h : M.Fits a (front a z))
    (ρ n : ℕ) (D : Block) (c : Cell) (d b : ℝ) (r : Answer) (S : List ℝ)
    (hk : 0 < D.data.length) :
    let k := D.data.length
    ∃ w, Trip M.step Store.width (entry a ρ n D c d b r S)
      ((padded ρ n D c d b r S).store z w)
      (frontFactor*((k+1)*(Nat.clog 2 k+1))) (frontFactor*(k+1)+S.length) := by
  have he : M.step^[saveArgs.length] (entry a ρ n D c d b r S) =
      mem (a+saveArgs.length) (arg c ρ n d b) (saved ρ n c d b r) (flatten rowWords D.data) [] S := by
    refine h.left.line rfl ?_
    simp only [entry,saveArgs,Line,load,pc,or_true,true_and,eq_self]
    rfl
  have hp := Pad.run D hk (saved ρ n c d b r) [] S
  obtain ⟨w,hw⟩ := hp h.right (arg c ρ n d b)
  refine ⟨w,((M.trip_of_eq he).join hw).mono ?_ ?_⟩
  · rw [frontFactor,Nat.add_mul Pad.factor,show saveArgs.length = 15 from rfl]
    have ht : 0 < (D.data.length+1)*(Nat.clog 2 D.data.length+1) := by positivity
    omega
  · rw [entry_width,show saveArgs.length = 15 from rfl,
      show (saved ρ n c d b r).length = 18 from rfl,List.length_nil,frontFactor,add_mul]
    omega

def finalStacks (ρ n : ℕ) (D : Block) (d b : ℝ) (u : Program.Stage) (S : List ℝ) : Stacks :=
  ⟨ans u.answer,flatten rowWords D.data,[],queue D.data.length ρ n d b u.children S⟩

/-- The residual implementation problem, with no machine-specific
addresses and no sorting, counting or padding of the input left to do. -/
def AfterPad (P : Program) (p : Part) (C : ℕ) :=
  ∀ (n : ℕ) (D : Block) (c : Cell) (d b : ℝ) (r : Answer) (S : List ℝ),
    Eligible P (n+1) D c d → ¬ (D.data.length:ℝ) ≤ d/P.param.ρ →
    let z := P.stage D c.expand b r
    p.Runs (padded P.param.ρ n D c (d/P.param.ρ) b r S)
      (finalStacks P.param.ρ n D (d/P.param.ρ) b z S) (C*z.spent) (C*z.space+S.length)

def splitCode (l : Labels) (p : Part) :=
  let a := l.split+saveArgs.length+Pad.part.size
  front l.split a ++ p.code a l.visit

theorem eligible_pos {P : Program} {n : ℕ} {D : Block} {c : Cell} {d : ℝ}
    (h : Eligible P (n+1) D c d) (hk : ¬ (D.data.length:ℝ) ≤ d/P.param.ρ) :
    0 < D.data.length := by
  obtain ⟨S,j,a,hp,_,_,ha,_,_,rfl⟩ := h
  have hn : 0 ≤ a.bound/P.param.ρ := by
    rw [(Builder.level_record P.builds hp ha).bound]; positivity
  exact Nat.cast_pos.mp (hn.trans_lt (lt_of_not_ge hk))

theorem front_floors (P : Program) (D : Block) (c : Cell) (b : ℝ) (r : Answer) :
    let z := P.stage D c.expand b r
    let k := D.data.length
    (k+1)*(Nat.clog 2 k+1) ≤ z.spent ∧ k+1 ≤ z.space := by
  have hs (k s u v w : ℕ) :
      (k+1)*(Nat.clog 2 k+1) ≤ Program.splitTime k s u v w ∧ k+1 ≤ Program.splitSlots k s := by
    unfold Program.splitTime Program.splitSlots
    have hh : (k+1)*(Nat.clog 2 k+1) ≤ 32*(s+1)*(k+1)*(Nat.clog 2 k+1) :=
      Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by positivity))
    have ht : k+1 ≤ 40*(s+1)*(k+1) := Nat.le_mul_of_pos_left _ (by positivity)
    omega
  simp only [Program.stage]
  exact ⟨le_trans (hs ..).1 ((Nat.le_add_left _ _).trans (Nat.le_add_left _ _)),
    le_trans (hs _ _ 0 0 0).2 ((Nat.le_add_left _ _).trans (Nat.le_add_left _ _))⟩

theorem AfterPad.split {P : Program} {p : Part} {C : ℕ} {M : Machine} {l : Labels}
    (h : AfterPad P p C) (hf : M.Fits l.split (splitCode l p)) :
    HasSplit M l P (frontFactor+C) := by
  intro n D c d b r S ha hk
  obtain ⟨v,hv⟩ := front_trip hf.left P.param.ρ n D c (d/P.param.ρ) b r S (eligible_pos ha hk)
  have hr := hf.right
  rw [front,List.length_append,Pad.part.length,← Nat.add_assoc] at hr
  obtain ⟨w,hw⟩ := h n D c d b r S ha hk hr v
  obtain ⟨ht,hs⟩ := front_floors P D c b r
  refine ⟨w,(hv.join hw).mono ?_ ?_⟩
  · rw [Nat.add_mul frontFactor]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ ht) _
  · have := Nat.mul_le_mul_left frontFactor hs
    rw [Nat.add_mul frontFactor]; omega

open Stopped

/-- The linked machine already provides the split front end. Only a
segment starting at the padded input is required from the caller. -/
theorem padded_indexed {α : Type*} (p : Part) (C : ℕ) (h : AfterPad program p C)
    (A : Finset α) (k : α → Key) (w v : α → ℝ)
    {L : List Row} (hl : L.Perm (rows A k w v))
    (hp : ∀ i ∈ A, 0 < (k i).2) (hn : ∀ i ∈ A, 0 ≤ w i ∧ 0 ≤ v i) :
    let M := machine program.param.ρ (splitCode (layout program.param.ρ) p)
    let r := Stopped.indexed A k w v
    ∃ t : ℕ, (t : ℝ) ≤ multiplier (frontFactor+C) * timeConstant * ((A.card : ℝ)+1)^2 ∧
      (∀ j ≥ t, M.output (M.step^[j] (Store.start L)) = some r) ∧
      (∀ i, ((M.step^[i] (Store.start L)).width : ℝ) ≤
        multiplier (frontFactor+C) * spaceConstant * ((A.card : ℝ)+1)) ∧
      r.2 = inputScore A k w v r.1 ∧ ∀ x, inputScore A k w v x ≤ r.2 := by
  let B := splitCode (layout program.param.ρ) p
  exact machine_indexed B (frontFactor+C) (h.split (linked program B 0).2.1) A k w v hl hp hn

end
end Lumii.PlaneCut.Ram.Dfs
