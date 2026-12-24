import Lumii.PlaneCut.Ram.Dfs.Fixed
import Lumii.PlaneCut.Ram.Local.Plot
import Lumii.PlaneCut.Ram.Unroll.Assembly
import Lumii.PlaneCut.Trace.Static.CellMasks
import Lumii.PlaneCut.Trace.Static.PairMasks

/-!
One deterministic finite program for planar depth. The assembled ROM
and the two natural constants are independent of every input, including
the number of labels and the number of distinct supports. The raw input
is a stack of five-word rows. Both closed sides pay on the same circle.
-/

namespace Lumii.PlaneCut.Ram.Dfs
open Input Device Stopped

set_option compiler.extract_closed false in
@[noinline] private def implementation (u : Unit) :=
  Unroll.assemble (Trace.Static.cell u) (Trace.Static.pair u)

set_option compiler.extract_closed false in
/-- Construct the fixed ROM only when explicitly requested. -/
@[noinline] def generate (u : Unit) : Device 15 2 := Unroll.link (implementation u)

/-- Seal the assembly for proofs so conversion cannot reduce the ROM. -/
private theorem implementation_exists : ∃ z, z = implementation () := ⟨_,rfl⟩

private noncomputable def params := implementation_exists.choose

private theorem params_spec : params = implementation () := implementation_exists.choose_spec

/-- Proof-facing name for the fixed device, without eager native initialization. -/
noncomputable def solver : Device 15 2 := Unroll.link params

theorem generate_eq : generate () = solver := congrArg Unroll.link params_spec.symm

theorem complete : ∃ p C, AfterPad program p C := by
  have h {a b : Trace.Static.Code Key} (ha : Trace.Static.Represents a Trace.cellMasks)
      (hb : Trace.Static.Represents b Trace.pairMasks) : ∃ p C, AfterPad program p C :=
    let z := Unroll.assemble a b
    ⟨z.2.1,z.2.2,(Unroll.assemble_spec ha hb).2⟩
  exact h Trace.Static.cell_spec Trace.Static.pair_spec

private noncomputable def price := frontFactor+params.2.2

noncomputable section

def clock : ℕ := ⌈(multiplier price : ℝ)*timeConstant⌉₊+1
def words : ℕ := ⌈(multiplier price : ℝ)*spaceConstant⌉₊+1

theorem solver_linked :
    let l := layout program.param.ρ
    let C := allowance program.param.ρ price
    Wiring solver l program.param.ρ ∧ HasLeaf solver l program C ∧ HasSplit solver l program C := by
  let linkedAt (z : ℕ × Part × ℕ) :=
    let M := Unroll.link z
    let l := layout program.param.ρ
    let C := allowance program.param.ρ (frontFactor+z.2.2)
    Wiring M l program.param.ρ ∧ HasLeaf M l program C ∧ HasSplit M l program C
  have h {a b : Trace.Static.Code Key} (ha : Trace.Static.Represents a Trace.cellMasks)
      (hb : Trace.Static.Represents b Trace.pairMasks)
      {z : ℕ × Part × ℕ} (hz : z = Unroll.assemble a b) : linkedAt z :=
    (congrArg linkedAt hz.symm).mp (Unroll.link_spec ha hb)
  exact h Trace.Static.cell_spec Trace.Static.pair_spec params_spec

theorem solver_run (L : List Row) (hp : ∀ a ∈ L, 0 < a.key.2) :
    let m := execute L
    ∃ t ≤ multiplier price * m.spent,
      (∀ j ≥ t, solver.output (solver.step^[j] (Store.start L)) = some m.answer) ∧
      ∀ i, (solver.step^[i] (Store.start L)).width ≤ multiplier price * m.space := by
  obtain ⟨g,hl,hs⟩ := solver_linked
  exact run g hl L hp (fun _ => hs)

private theorem round_budget {a n m : ℕ} {C : ℝ} (ha : a ≤ multiplier price * m)
    (hm : (m:ℝ) ≤ C*n) : a ≤ (⌈(multiplier price : ℝ)*C⌉₊+1)*n := by
  have h : (multiplier price : ℝ)*C ≤ ((⌈(multiplier price : ℝ)*C⌉₊+1:ℕ):ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_succ _))
  apply ha.trans
  apply (Nat.cast_le (α := ℝ)).mp
  rw [Nat.cast_mul,Nat.cast_mul]
  exact (mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg _)).trans
    (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _))

private theorem grouped_budget (P : Program) (D : Block) (hp : Positive D.keys) :
    let m := P.root D
    let k := D.data.length
    ((1+6*k+m.spent : ℕ) : ℝ) ≤ P.time * ((k+1)^2 : ℕ) ∧
      ((5*(k+1)+m.space : ℕ) : ℝ) ≤ P.space * (k+1 : ℕ) := by
  obtain ⟨_,ht,hw⟩ := P.root_spec hp D.agrees_lookup
  have hr : 0 ≤ P.rootTime := le_max_left _ _
  have hs : 0 ≤ P.rootSpace := mul_nonneg (by norm_num) P.spaceScale_nonneg
  dsimp only [Program.time,Program.space]
  push_cast
  constructor
  · nlinarith [mul_nonneg hr (Nat.cast_nonneg (α := ℝ) D.data.length)]
  · linarith

/-- Continue with the grouped block already on tape 0. No condition on
the scratch registers, input order or number of distinct keys is needed. -/
theorem grouped_spec (D : Block) (hp : Positive D.keys) (u : Fin 15 → ℝ) :
    ∃ t ≤ clock * (D.data.length+1)^2,
      (∀ j ≥ t, solver.output (solver.step^[j] (grouped D u)) = some (program.root D).answer) ∧
      ∀ i, (solver.step^[i] (grouped D u)).width ≤ words * (D.data.length+1) := by
  obtain ⟨g,hl,hs⟩ := solver_linked
  obtain ⟨t,ht,he,hw⟩ := grouped_run g hl hs D hp u
  obtain ⟨ht',hw'⟩ := grouped_budget program D hp
  exact ⟨t,round_budget ht ht',he,fun i => round_budget (hw i) hw'⟩

/-- There is no distinct-support cutoff. Space includes the initial
input, all waiting frames and the scratch traversed inside each step. -/
theorem solver_spec (L : List Row) (hp : ∀ a ∈ L, 0 < a.key.2)
    (hn : ∀ a ∈ L, 0 ≤ a.inside ∧ 0 ≤ a.outside) :
    let r := (execute L).answer
    ∃ t ≤ clock * (L.length+1)^2,
      (∀ j ≥ t, solver.output (solver.step^[j] (Store.start L)) = some r) ∧
      (∀ i, (solver.step^[i] (Store.start L)).width ≤ words * (L.length+1)) ∧
      r.2 = rowScore L r.1 ∧ ∀ x, rowScore L x ≤ r.2 := by
  obtain ⟨t,ht,he,hs⟩ := solver_run L hp
  obtain ⟨eq,hmax,hT,hW⟩ := execute_spec L hp hn
  refine ⟨t,round_budget ht ?_,he,fun i => round_budget (hs i) ?_,eq,hmax⟩
  · simpa only [Nat.cast_pow,Nat.cast_add,Nat.cast_one] using hT
  · simpa only [Nat.cast_add,Nat.cast_one] using hW

/-- Original labelled objective, independent of the order of the input tape. -/
theorem solver_indexed {α : Type*} (A : Finset α) (k : α → Key) (w v : α → ℝ)
    {L : List Row} (hl : L.Perm (rows A k w v))
    (hp : ∀ i ∈ A, 0 < (k i).2) (hn : ∀ i ∈ A, 0 ≤ w i ∧ 0 ≤ v i) :
    let r := Stopped.indexed A k w v
    ∃ t ≤ clock * (A.card+1)^2,
      (∀ j ≥ t, solver.output (solver.step^[j] (Store.start L)) = some r) ∧
      (∀ i, (solver.step^[i] (Store.start L)).width ≤ words * (A.card+1)) ∧
      r.2 = inputScore A k w v r.1 ∧ ∀ x, inputScore A k w v x ≤ r.2 := by
  have hpos (a : Row) (ha : a ∈ L) : 0 < a.key.2 := by
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp (hl.mem_iff.mp ha)
    exact hp i (Finset.mem_toList.mp hi)
  obtain ⟨t,ht,he,hs⟩ := solver_run L hpos
  obtain ⟨eq,hT,hW⟩ := execute_indexed A k w v hl hp
  refine ⟨t,round_budget ht ?_,fun j hj => (he j hj).trans (congrArg some eq),
    fun i => round_budget (hs i) ?_,Stopped.indexed_spec A k w v hp hn⟩
  · simpa only [Nat.cast_pow,Nat.cast_add,Nat.cast_one] using hT
  · simpa only [Nat.cast_add,Nat.cast_one] using hW

/-- One finite ROM and positive constants before all input quantifiers.
The output predicate requires the machine to have exited the ROM. -/
theorem quadratic_indexed :
    ∃ (M : Device 15 2) (T W : ℕ), 0 < T ∧ 0 < W ∧
      ∀ {α : Type*} (A : Finset α) (k : α → Key) (w v : α → ℝ)
        {L : List Row}, L.Perm (rows A k w v) →
        (∀ i ∈ A, 0 < (k i).2) → (∀ i ∈ A, 0 ≤ w i ∧ 0 ≤ v i) →
        let r := Stopped.indexed A k w v
        ∃ t ≤ T * (A.card+1)^2,
          (∀ j ≥ t, M.output (M.step^[j] (Store.start L)) = some r) ∧
          (∀ i, (M.step^[i] (Store.start L)).width ≤ W * (A.card+1)) ∧
          r.2 = inputScore A k w v r.1 ∧ ∀ x, inputScore A k w v x ≤ r.2 := by
  refine ⟨solver,clock,words,Nat.succ_pos _,Nat.succ_pos _,?_⟩
  intro α A k w v L hl hp hn
  exact solver_indexed A k w v hl hp hn

end
end Lumii.PlaneCut.Ram.Dfs
