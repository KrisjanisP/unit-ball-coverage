import Lumii.PlaneCut.Weighted.Root

/-!
The stopped solver on a list of input records. Each occurrence, including
an exact duplicate, has its own two closed-side weights. Indexing the list
and reordering it occur only in the proof.
-/

open Lumii.SphereChart

namespace Lumii.PlaneCut.Stopped
noncomputable section
open scoped Classical
open Input

def program : Program :=
  ⟨Trace.catalogue,Trace.engine,Construction.settings,Trace.geometric,Trace.table_spec⟩

def execute (L : List Row) := program.execute L

def timeConstant := program.time
def spaceConstant := program.space

theorem execute_perm {L M : List Row} (h : L.Perm M) (hp : ∀ r ∈ L, 0 < r.key.2) :
    (execute L).answer = (execute M).answer :=
  program.execute_perm h hp

variable {α : Type*}

/-- In the indexed interface the input rows can be supplied in any
order. Only the returned answer must be identical across permutations.
Bound each run using its own comparison count. -/
theorem execute_indexed (A : Finset α) (f : α → Key) (w v : α → ℝ)
    {L : List Row} (hl : L.Perm (rows A f w v)) (hp : ∀ i ∈ A, 0 < (f i).2) :
    let r := execute L
    r.answer = indexed A f w v ∧
      (r.spent : ℝ) ≤ timeConstant * ((A.card : ℝ)+1)^2 ∧
      (r.space : ℝ) ≤ spaceConstant * ((A.card : ℝ)+1) := by
  have hpos : ∀ r ∈ rows A f w v, 0 < r.key.2 := by
    intro r hr
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hr
    exact hp a (Finset.mem_toList.mp ha)
  have h : ∀ r ∈ L, 0 < r.key.2 := fun r hr => hpos r (hl.mem_iff.mp hr)
  have eq := (program.execute_spec (rows A f w v) hpos).1
  have hk : ((rows A f w v).map Row.key).toFinset = A.image f :=
    (group_keys _).symm.trans (group_rows_keys _ _ _ _)
  have hw (g : Row → ℝ) :
      coefficient g (rows A f w v) = groupedWeight A f (fun a => g ⟨f a,w a,v a⟩) :=
    funext (coefficient_rows A f w v g)
  rw [hk,hw,hw] at eq
  have hb := (program.execute_spec L h).2
  rw [hl.length_eq,show (rows A f w v).length = A.card by simp [rows]] at hb
  exact ⟨(execute_perm hl h).trans eq,hb⟩

def rowScore (L : List Row) (x : Plane) := (L.map (·.pay x)).sum

private theorem index_rows (L : List Row) :
    L.Perm (rows Finset.univ (fun i => (L.get i).key)
      (fun i => (L.get i).inside) (fun i => (L.get i).outside)) := by
  have hi : (List.finRange L.length).Perm (Finset.univ : Finset (Fin L.length)).toList := by
    apply (List.perm_ext_iff_of_nodup (List.nodup_finRange _) (Finset.nodup_toList _)).mpr
    simp
  have he := hi.map L.get
  rw [← List.ofFn_eq_map,List.ofFn_get] at he
  exact he

private theorem score_eq (L : List Row) (x : Plane) :
    rowScore L x = inputScore Finset.univ (fun i => (L.get i).key)
      (fun i => (L.get i).inside) (fun i => (L.get i).outside) x := by
  unfold rowScore
  rw [((index_rows L).map _).sum_eq]
  simp only [rows,List.map_map,Function.comp_apply,Finset.sum_map_toList,inputScore,
    Row.pay,Ram.pay_eq]

/-- One list traversal, one attaining point, and natural-number meters
for accumulated structural work and the peak reserved slots. -/
theorem execute_spec (L : List Row) (hp : ∀ r ∈ L, 0 < r.key.2)
    (hn : ∀ r ∈ L, 0 ≤ r.inside ∧ 0 ≤ r.outside) :
    let r := execute L
    r.answer.2 = rowScore L r.answer.1 ∧
    (∀ x, rowScore L x ≤ r.answer.2) ∧
    (r.spent : ℝ) ≤ timeConstant * ((L.length : ℝ)+1)^2 ∧
    (r.space : ℝ) ≤ spaceConstant * ((L.length : ℝ)+1) := by
  have hi : ∀ i ∈ (Finset.univ : Finset (Fin L.length)), 0 < (L.get i).key.2 :=
    fun _ _ => hp _ (List.get_mem _ _)
  obtain ⟨eq,hw,hs⟩ := execute_indexed _ _ _ _ (index_rows L) hi
  have h := indexed_spec _ _ (fun i => (L.get i).inside) (fun i => (L.get i).outside)
    hi (fun _ _ => hn _ (List.get_mem _ _))
  simp only [Finset.card_univ,Fintype.card_fin] at hw hs
  simp only [eq,score_eq]
  exact ⟨h.1,h.2,hw,hs⟩

end
end Lumii.PlaneCut.Stopped
