import Lumii.PlaneCut.Ram.Fast.Prefix
import Lumii.PlaneCut.Ram.RootSplit

/-!
One finite ROM. After the quasilinear prefix its time and live words
depend only on the number of distinct supports. The input may be empty.
-/

open Lumii.SphereChart
namespace Lumii.PlaneCut.Ram.Fast
open Input Device Stopped

set_option compiler.extract_closed false in
@[noinline] def generate (u : Unit) : Device 15 2 := (Dfs.generate u).prepend code

noncomputable def solver : Device 15 2 := Dfs.solver.prepend code

theorem generate_eq : generate () = solver := congrArg (·.prepend code) Dfs.generate_eq

noncomputable section

def words := max factor Dfs.words

/-- Every later state is the relocation of the same search on the
grouped tape. In particular there is no second grouping pass. -/
theorem handoff (L : List Row) :
    ∃ (u : Fin 15 → ℝ) (a : ℕ), a ≤ factor * bill L.length ∧
      (∀ i ≤ a, (solver.step^[i] (Store.start L)).width ≤ factor * (L.length+1)) ∧
      ∀ b : ℕ, solver.step^[b+a] (Store.start L) =
        moved code (Dfs.solver.step^[b] (Dfs.grouped (block L) u)) := by
  obtain ⟨u,a,ha,he,hw⟩ := prefix_trip Dfs.solver L
  refine ⟨u,a,ha,hw,fun b => ?_⟩
  rw [Function.iterate_add_apply,solver,he,prepend_iterate]

theorem run (L : List Row) (hp : Positive (block L).keys) :
    let k := (block L).data.length
    ∃ t ≤ factor * bill L.length + Dfs.clock * (k+1)^2,
      (∀ j ≥ t, solver.output (solver.step^[j] (Store.start L)) =
        some (program.root (block L)).answer) ∧
      ∀ i, (solver.step^[i] (Store.start L)).width ≤
        max (factor * (L.length+1)) (Dfs.words * (k+1)) := by
  obtain ⟨u,a,ha,hw,hs⟩ := handoff L
  obtain ⟨b,hb,ho,hq⟩ := Dfs.grouped_spec (block L) hp u
  refine ⟨b+a,by rw [Nat.add_comm]; exact Nat.add_le_add ha hb,?_,?_⟩
  · intro j hj
    rw [← Nat.sub_add_cancel (show a ≤ j by omega),hs,solver,prepend_output]
    exact ho _ (by omega)
  · intro i
    rcases le_or_gt i a with h|h
    · exact (hw i h).trans (le_max_left _ _)
    rw [← Nat.sub_add_cancel h.le,hs,moved_width]
    exact (hq _).trans (le_max_right _ _)

theorem empty :
    ∃ t ≤ factor + Dfs.clock,
      (∀ j ≥ t, solver.output (solver.step^[j] (Store.start [])) = some (0,0)) ∧
      ∀ i, (solver.step^[i] (Store.start [])).width ≤ words := by
  have h : (block []).data = [] := by simp [block,collapse,ordered]
  have hp : Positive (block []).keys := by simp [Positive,Block.keys_eq,h]
  have hr := run [] hp
  have ht : bill 0 = 1 := by simp [bill]
  have he : (program.root (block [])).answer = (0,0) := by
    simp only [Program.root,h,List.length_nil,ite_true]
  simpa only [h,he,List.length_nil,ht,Nat.zero_add,one_pow,Nat.mul_one,words] using hr

variable {α : Type*}

private theorem block_pos (A : Finset α) (z : α → Plane) (r w v : α → ℝ)
    {L : List Row} (hl : L.Perm (rows A (fun i => (z i,r i)) w v))
    (hp : ∀ i ∈ A, 0 < r i) : Positive (block L).keys := by
  rw [(block_spec A z r w v hl).1]
  intro u hu
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hu
  exact pow_pos (hp i hi) _

/-- For n labels and k distinct supports: sort n, then cut on k.
One attaining point works for every ordering, with multiplicities. -/
theorem indexed (A : Finset α) (z : α → Plane) (r w v : α → ℝ)
    (hp : ∀ i ∈ A, 0 < r i) (hn : ∀ i ∈ A, 0 ≤ w i ∧ 0 ≤ v i) :
    let k := (A.image (fun i => (z i,r i^2))).card
    ∃ x, (∀ y, Radius.depth A z r w v y ≤ Radius.depth A z r w v x) ∧
      ∀ {L : List Row}, L.Perm (rows A (fun i => (z i,r i)) w v) →
        ∃ t ≤ factor * bill A.card + Dfs.clock * (k+1)^2,
          (∀ j ≥ t, solver.output (solver.step^[j] (Store.start L)) =
            some (x,Radius.depth A z r w v x)) ∧
          ∀ i, (solver.step^[i] (Store.start L)).width ≤ words * (A.card+1) := by
  let f := fun i => (z i,r i^2)
  let a := Stopped.indexed A f w v
  have hf : ∀ i ∈ A, 0 < (f i).2 := fun i hi => pow_pos (hp i hi) _
  obtain ⟨he,hmax⟩ := Stopped.indexed_spec A f w v hf hn
  have eq : Radius.depth A z r w v a.1 = a.2 := (Radius.depth_eq A z r w v hp _).trans he.symm
  refine ⟨a.1,fun y => ?_,?_⟩
  · rw [eq,Radius.depth_eq A z r w v hp]; exact hmax y
  intro L hl
  have hlen : L.length = A.card := hl.length_eq.trans (by simp [rows])
  have hpos := block_pos A z r w v hl hp
  obtain ⟨hk,hw⟩ := block_spec A z r w v hl
  have ha : (program.root (block L)).answer = a := by
    have h := (program.root_spec hpos hw).1
    rw [hk] at h
    exact h
  have h := run L hpos
  dsimp only at h
  rw [← (block L).keys_card,hk,hlen,ha] at h
  obtain ⟨t,ht,ho,hs⟩ := h
  rw [eq]
  refine ⟨t,ht,ho,fun i => (hs i).trans (max_le ?_ ?_)⟩
  · exact Nat.mul_le_mul_right _ (le_max_left _ _)
  · exact Nat.mul_le_mul (le_max_right _ _) (Nat.add_le_add_right Finset.card_image_le _)

theorem root_split (A : Finset α) (z : α → Plane) (r w v : α → ℝ)
    {L : List Row} (hl : L.Perm (rows A (fun i => (z i,r i)) w v))
    (hp : ∀ i ∈ A, 0 < r i)
    (hm : program.param.ρ ≤ (A.image (fun i => (z i,r i^2))).card) :
    let l := Dfs.layout program.param.ρ
    ∃ i j : ℕ, i < j ∧
      (solver.step^[i] (Store.start L)).pc = code.length + l.split ∧
      (solver.step^[j] (Store.start L)).pc = code.length + l.visit := by
  have hpos := block_pos A z r w v hl hp
  have hlen : program.param.ρ ≤ (block L).data.length := by
    rw [← (block L).keys_card,(block_spec A z r w v hl).1]; exact hm
  obtain ⟨u,a,_,_,hs⟩ := handoff L
  obtain ⟨i,j,hij,hi,hj⟩ := Dfs.grouped_split _ hpos hlen u
  refine ⟨i+a,j+a,Nat.add_lt_add_right hij _,?_,?_⟩
  · rw [hs,moved,hi]
  · rw [hs,moved,hj]

end
end Lumii.PlaneCut.Ram.Fast
