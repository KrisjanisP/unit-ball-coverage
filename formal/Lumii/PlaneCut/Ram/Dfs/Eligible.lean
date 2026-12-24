import Lumii.PlaneCut.Weighted.Execute

namespace Lumii.PlaneCut.Ram.Dfs
noncomputable section
open scoped Classical
open Input Direct Trapezoid

/-- A DFS call representing a cursor of the mathematical plan. -/
def Eligible (P : Program) (n : ℕ) (D : Block) (c : Cell) (d : ℝ) : Prop :=
  ∃ (S : Finset Key) (j : ℕ) (a : Cursor Trapezoid),
    Positive S ∧ S.Nonempty ∧ j+n = Nat.log P.base.ρ S.card ∧
      a ∈ P.base.plan.level (P.base.start S) j ∧
      D.keys = a.active ∧ c = Cell.save a.id ∧ d = a.bound

theorem Eligible.root (P : Program) (D : Block) (hp : Positive D.keys)
    (hk : D.data.length ≠ 0) :
    Eligible P (Nat.log P.param.ρ D.data.length) D (Cell.save (Trapezoid.square D.bound))
      D.data.length := by
  have hs : D.keys.Nonempty := Finset.card_pos.mp (by rw [D.keys_card]; omega)
  refine ⟨D.keys,0,P.base.start D.keys,hp,hs,?_,by simp [Plan.level],rfl,?_,?_⟩
  · rw [Nat.zero_add,D.keys_card]
    rfl
  · rw [D.bound_eq]
    rfl
  · change (D.data.length : ℝ) = (D.keys.card : ℝ)
    rw [D.keys_card]

variable {P : Program} {n : ℕ} {D : Block} {c : Cell} {d : ℝ}

theorem Eligible.leaf (h : Eligible P 0 D c d) : D.data.length < P.param.ρ := by
  obtain ⟨S,j,a,hp,hs,hj,ha,hd,_,_⟩ := h
  have hload : P.base.plan.load S a = D.data.length :=
    (congrArg Finset.card (Builder.level_record P.builds hp ha).active.symm).trans
      ((congrArg Finset.card hd.symm).trans D.keys_card)
  simp only [Nat.add_zero] at hj
  subst j
  have hl := (Builder.schedule P.builds hp hs).leaf_load ha
  rw [hload,Nat.cast_lt] at hl
  exact hl

theorem Eligible.carry (h : Eligible P (n+1) D c d)
    (hk : (D.data.length : ℝ) ≤ d/P.param.ρ) : Eligible P n D c (d/P.param.ρ) := by
  obtain ⟨S,j,a,hp,hs,hj,ha,hd,rfl,rfl⟩ := h
  have hsize : D.data.length = a.active.card :=
    D.keys_card.symm.trans (congrArg Finset.card hd)
  have hcarry : (a.active.card : ℝ) ≤ a.bound / P.base.ρ := by
    rw [← hsize]
    exact hk
  have empty : P.base.sample a = ∅ := by rw [Builder.sample,ite_eq_left hcarry]
  have own : conflicts a.active (P.base.cell a.id) = a.active := by
    rw [(Builder.level_record P.builds hp ha).active,conflicts_nested (Set.Subset.refl _)]
  have hc : {a with bound := a.bound / P.base.ρ} ∈ P.base.plan.children a := by
    simp only [Builder.plan,empty,(P.builds.carry a.id).2,List.map_cons,List.map_nil,
      List.mem_singleton,Builder.descend,own]
  exact ⟨S,j+1,{a with bound := a.bound / P.base.ρ},hp,hs,by omega,
    List.mem_flatMap.mpr ⟨a,ha,hc⟩,hd,rfl,rfl⟩

theorem Eligible.child (h : Eligible P (n+1) D c d)
    (hk : ¬ (D.data.length : ℝ) ≤ d/P.param.ρ) (b : ℝ) (r : Answer) (u : Cell)
    (hu : u ∈ (P.stage D c.expand b r).children) :
    Eligible P n (D.scan u.expand).1 u (d/P.param.ρ) := by
  obtain ⟨S,j,a,hp,hs,hj,ha,hd,rfl,rfl⟩ := h
  have hsize : D.data.length = a.active.card :=
    D.keys_card.symm.trans (congrArg Finset.card hd)
  have hlarge : ¬ (a.active.card : ℝ) ≤ a.bound / P.base.ρ := by
    rw [← hsize]
    exact hk
  rw [Cell.expand_save,(P.stage_spec hp ha hlarge D.agrees_lookup hd b r).2.1] at hu
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hu
  have hc : P.base.descend a v ∈ P.base.plan.children a := List.mem_map_of_mem hv
  have recd := Builder.level_record P.builds hp ha
  have pos : Positive a.active := fun k hmem =>
    hp _ (conflicts_subset (recd.active ▸ hmem : k ∈ conflicts S (P.base.cell a.id)))
  have es := (D.agrees_lookup.scan v).2
  rw [hd,Trapezoid.scan_eq v _ _ _ pos] at es
  rw [Cell.expand_save]
  exact ⟨S,j+1,P.base.descend a v,hp,hs,by omega,
    List.mem_flatMap.mpr ⟨a,ha,hc⟩,congrArg Prod.fst es,rfl,rfl⟩

end
end Lumii.PlaneCut.Ram.Dfs
