import Lumii.PlaneCut.Ram.Dfs.Run
import Lumii.PlaneCut.Ram.Leaf

/-!
Link the leaf program once. Its start and return addresses precede
the only remaining routine, so neither depends on that routine's size.
If the grouped input is below the ratio, no split code is needed.
-/

namespace Lumii.PlaneCut.Ram.Dfs
noncomputable section
open Input Device Control Scan Stopped

def leafROM (ρ : ℕ) := Leaf.code (labels ρ 0).leaf (labels ρ 0).ret ρ
def layout (ρ : ℕ) := labels ρ (leafROM ρ).length
def machine (ρ : ℕ) (B : List Ins) := link ρ (leafROM ρ) B
def allowance (ρ C : ℕ) := max (23+5*ρ+(leafROM ρ).length) C

theorem linked (P : Program) (B : List Ins) (C : ℕ) :
    let ρ := P.param.ρ
    let M := machine ρ B
    let l := layout ρ
    Wiring M l ρ ∧ M.Fits l.split B ∧ HasLeaf M l P (allowance ρ C) := by
  let ρ := P.param.ρ
  let l := layout ρ
  let M := machine ρ B
  obtain ⟨hg,hl,hs⟩ := link_spec ρ (leafROM ρ) B
  have h : M.Fits l.leaf (Leaf.code l.leaf l.ret ρ) := hl
  refine ⟨hg,hs,?_⟩
  intro D c d b r S hk
  obtain ⟨w,hw⟩ := Leaf.code_trip h D c d b r S hk
  have hle : 23+5*ρ+(Leaf.code l.leaf l.ret ρ).length ≤ allowance ρ C := le_max_left _ _
  exact ⟨w,hw.mono ((Nat.le_add_left _ _).trans hle) (Nat.add_le_add_right hle _)⟩

theorem HasSplit.mono {M : Machine} {l : Labels} {P : Program} {C E : ℕ}
    (h : HasSplit M l P C) (he : C ≤ E) : HasSplit M l P E := by
  intro n D c d b r S ha hk
  obtain ⟨v,hv⟩ := h n D c d b r S ha hk
  exact ⟨v,hv.mono (Nat.mul_le_mul_right _ he)
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ he) _)⟩

def multiplier (C : ℕ) := factor program (allowance program.param.ρ C)

variable {α : Type*}

/-- The only machine premise concerns a genuine, non-carry split.
The ROM and the constant are fixed before the input is enumerated. -/
theorem machine_indexed (B : List Ins) (C : ℕ)
    (h : HasSplit (machine program.param.ρ B) (layout program.param.ρ) program C)
    (A : Finset α) (k : α → Key) (w v : α → ℝ)
    {L : List Row} (hl : L.Perm (rows A k w v))
    (hp : ∀ i ∈ A, 0 < (k i).2) (hn : ∀ i ∈ A, 0 ≤ w i ∧ 0 ≤ v i) :
    let M := machine program.param.ρ B
    let r := Stopped.indexed A k w v
    ∃ t : ℕ, (t : ℝ) ≤ multiplier C * timeConstant * ((A.card : ℝ)+1)^2 ∧
      (∀ j ≥ t, M.output (M.step^[j] (Store.start L)) = some r) ∧
      (∀ i, ((M.step^[i] (Store.start L)).width : ℝ) ≤
        multiplier C * spaceConstant * ((A.card : ℝ)+1)) ∧
      r.2 = inputScore A k w v r.1 ∧ ∀ x, inputScore A k w v x ≤ r.2 := by
  obtain ⟨g,_,f⟩ := linked program B C
  exact indexed g f A k w v hl hp hn (fun _ => h.mono (le_max_right _ _))

/-- Unconditional execution on one machine with no split segment.
Only the number of distinct supports is bounded. The input may
contain arbitrarily many coincident rows, with independent weights. -/
theorem base_indexed (A : Finset α) (k : α → Key) (w v : α → ℝ)
    (small : (A.image k).card < program.param.ρ)
    {L : List Row} (hl : L.Perm (rows A k w v))
    (hp : ∀ i ∈ A, 0 < (k i).2) (hn : ∀ i ∈ A, 0 ≤ w i ∧ 0 ≤ v i) :
    let M := machine program.param.ρ []
    let r := Stopped.indexed A k w v
    ∃ t : ℕ, (t : ℝ) ≤ multiplier 0 * timeConstant * ((A.card : ℝ)+1)^2 ∧
      (∀ j ≥ t, M.output (M.step^[j] (Store.start L)) = some r) ∧
      (∀ i, ((M.step^[i] (Store.start L)).width : ℝ) ≤
        multiplier 0 * spaceConstant * ((A.card : ℝ)+1)) ∧
      r.2 = inputScore A k w v r.1 ∧ ∀ x, inputScore A k w v x ≤ r.2 := by
  obtain ⟨g,_,f⟩ := linked program [] 0
  apply indexed g f A k w v hl hp hn
  have he : (Block.ofList L).keys = A.image k := by
    rw [(Block.ofList L).keys_eq.trans (group_keys L),
      ← group_rows_keys A k w v,group_keys]
    ext a
    exact List.mem_toFinset.trans ((hl.map Row.key).mem_iff.trans List.mem_toFinset.symm)
  rw [← Block.keys_card,he]
  exact fun h => (small.not_ge h).elim

end
end Lumii.PlaneCut.Ram.Dfs
