import Lumii.PlaneCut.Ram.Dfs.Walk

/-!
From the first word of input to a stable, off-ROM answer. The two
local contracts refer to the very same machine at fixed addresses.
-/

namespace Lumii.PlaneCut.Ram.Dfs
noncomputable section
open Input Device Control Scan Direct Stopped

variable {M : Machine} {l : Labels} {P : Program} {C : ℕ}

def factor (P : Program) (C : ℕ) := C+6000+2*P.param.ρ

private theorem overhead (n g t s C ρ : ℕ) :
    119*n+61*g+72+2*ρ + (C+6000)*t + 1 ≤
      (C+6000+2*ρ)*(1+6*n+g+t) ∧
    max (max (75+5*n) ((C+6000)*s)) 24 ≤ (C+6000+2*ρ)*(5*(n+1)+s) := by
  constructor
  · nlinarith
  · refine max_le (max_le ?_ ?_) ?_ <;> nlinarith

private theorem run_from (g : Wiring M l P.param.ρ) (leaf : HasLeaf M l P C)
    (D : Block) (hpos : Positive D.keys) (split : P.param.ρ ≤ D.data.length → HasSplit M l P C)
    (s : Mem) (n tests : ℕ) (v : Fin 15 → ℝ)
    (hv : Trip M.step Store.width s
      (if D.data.length = 0 then back l.ret v (0,0) [] else first l.call P.param.ρ D)
      (119*n+61*tests+72+2*P.param.ρ) (75+5*n)) :
    let m := P.root D
    ∃ t ≤ factor P C * (1+6*n+tests+m.spent),
      (∀ j ≥ t, M.output (M.step^[j] s) = some m.answer) ∧
      ∀ i, (M.step^[i] s).width ≤ factor P C * (5*(n+1)+m.space) := by
  let m := P.root D
  let x := if D.data.length = 0 then back l.ret v (0,0) [] else first l.call P.param.ρ D
  have hand : ∃ w, Trip M.step Store.width x (back l.ret w m.answer [])
      ((C+6000)*m.spent) (max (75+5*n) ((C+6000)*m.space)) := by
    unfold x m
    rw [Program.root]
    dsimp only
    by_cases hk : D.data.length = 0
    · rw [ite_eq_left hk,ite_eq_left hk]
      refine ⟨v,(Trip.refl _ _ _).mono (Nat.zero_le _) ?_⟩
      rw [back_width,List.length_nil]; omega
    · rw [ite_eq_right hk,ite_eq_right hk]
      have hlarge (hn : 0 < Nat.log P.param.ρ D.data.length) : P.param.ρ ≤ D.data.length := by
        simpa only [pow_one] using (Nat.le_log_iff_pow_le P.param.ratio hk).mp
          (show 1 ≤ Nat.log P.param.ρ D.data.length from hn)
      obtain ⟨w,hw⟩ := walk_trip g leaf (Eligible.root P D hpos hk) (split ∘ hlarge) 0
        (point D.bound D.bound,(D.data.map Row.outside).sum) []
      exact ⟨w,hw.mono le_rfl (by rw [List.length_nil,add_zero]; exact le_max_right _ _)⟩
  obtain ⟨w,hw⟩ := hand
  have ho := finish_eq g w m.answer
  have hlast := M.trip_of_eq (i := 1) (x := back l.ret w m.answer []) rfl
  have h := (hv.join hw).join hlast
  obtain ⟨ht,hs⟩ := overhead n tests m.spent m.space C P.param.ρ
  rw [back_width,List.length_nil,add_zero,← max_assoc (75+5*n) (75+5*n),
    max_self] at h
  obtain ⟨t,ht',he,hb⟩ := (h.mono ht hs).extend (output_fixed ho)
  exact ⟨t,ht',fun j hj => (congrArg M.output (he j hj)).trans ho,hb⟩

theorem run (g : Wiring M l P.param.ρ) (leaf : HasLeaf M l P C)
    (L : List Row) (hp : ∀ a ∈ L, 0 < a.key.2)
    (split : P.param.ρ ≤ (Block.ofList L).data.length → HasSplit M l P C) :
    let m := P.execute L
    ∃ t ≤ factor P C * m.spent,
      (∀ j ≥ t, M.output (M.step^[j] (Store.start L)) = some m.answer) ∧
      ∀ i, (M.step^[i] (Store.start L)).width ≤ factor P C * m.space := by
  let D := Block.ofList L
  have hpos : Positive D.keys := by
    rw [D.keys_eq.trans (group_keys L)]
    intro k hk
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hk)
    exact hp r hr
  obtain ⟨v,hv⟩ := startup_trip g.start P.param.ratio L
  exact run_from g leaf D hpos split _ L.length (group L).2 v hv

theorem grouped_run (g : Wiring M l P.param.ρ) (leaf : HasLeaf M l P C)
    (split : HasSplit M l P C) (D : Block) (hp : Positive D.keys) (u : Fin 15 → ℝ) :
    let m := P.root D
    let k := D.data.length
    ∃ t ≤ factor P C * (1+6*k+m.spent),
      (∀ j ≥ t, M.output (M.step^[j] (grouped D u)) = some m.answer) ∧
      ∀ i, (M.step^[i] (grouped D u)).width ≤ factor P C * (5*(k+1)+m.space) := by
  obtain ⟨v,hv⟩ := grouped_trip g.start P.param.ratio D u
  exact run_from g leaf D hp (fun _ => split) _ D.data.length 0 v (hv.mono (by omega) le_rfl)

/-- Every input order is charged for its own comparisons. The optimum
and its point are independent of that order. -/
theorem indexed (g : Wiring M l program.param.ρ) (leaf : HasLeaf M l program C)
    {α : Type*} (A : Finset α) (k : α → Key) (w v : α → ℝ)
    {L : List Row} (hl : L.Perm (rows A k w v))
    (hp : ∀ i ∈ A, 0 < (k i).2) (hn : ∀ i ∈ A, 0 ≤ w i ∧ 0 ≤ v i)
    (split : program.param.ρ ≤ (Block.ofList L).data.length → HasSplit M l program C) :
    let r := Stopped.indexed A k w v
    ∃ t : ℕ, (t : ℝ) ≤ factor program C * timeConstant * ((A.card : ℝ)+1)^2 ∧
      (∀ j ≥ t, M.output (M.step^[j] (Store.start L)) = some r) ∧
      (∀ i, ((M.step^[i] (Store.start L)).width : ℝ) ≤
        factor program C * spaceConstant * ((A.card : ℝ)+1)) ∧
      r.2 = inputScore A k w v r.1 ∧ ∀ x, inputScore A k w v x ≤ r.2 := by
  have hpos (a : Row) (ha : a ∈ L) : 0 < a.key.2 := by
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp (hl.mem_iff.mp ha)
    exact hp i (Finset.mem_toList.mp hi)
  obtain ⟨t,ht,he,hs⟩ := run g leaf L hpos split
  obtain ⟨eq,hT,hS⟩ := Stopped.execute_indexed A k w v hl hp
  have hF : (0 : ℝ) ≤ factor program C := Nat.cast_nonneg _
  refine ⟨t,?_,fun j hj => (he j hj).trans (congrArg some eq),?_,Stopped.indexed_spec A k w v hp hn⟩
  · rw [mul_assoc]
    exact (show (t : ℝ) ≤ factor program C * ((execute L).spent : ℝ) by exact_mod_cast ht).trans
      (mul_le_mul_of_nonneg_left hT hF)
  · intro i
    rw [mul_assoc]
    exact (show ((M.step^[i] (Store.start L)).width : ℝ) ≤
      factor program C * ((execute L).space : ℝ) by exact_mod_cast hs i).trans
      (mul_le_mul_of_nonneg_left hS hF)

end
end Lumii.PlaneCut.Ram.Dfs
