import Lumii.PlaneCut.Sort.Jobs

/-!
List the sorts at one visit: leaf witnesses, or padding, the ordered pool
at each draw, four drawing scans and each sparse event stream. Carries have
no sorts. Zero-size jobs for vertices charge no comparisons.
-/

open Lumii.PlanarCandidates

namespace Lumii.PlaneCut.Sort
noncomputable section
open scoped Classical

def drawingJobs (c : Trapezoid) (H : Finset Key) : List Job :=
  if H = ∅ then [] else
    [records (Wall.nodes c H), records (Wall.arcs c H),
      records (Wall.walls c H), records (Wall.faces c H)]

theorem drawing_slots (c : Trapezoid) (H : Finset Key) :
    slots (drawingJobs c H) ≤
      (Wall.drawing.features H c).length + (Wall.drawing.pieces H c).length + 4 := by
  by_cases h : H = ∅
  · simp [drawingJobs,h,slots]
  · simp only [drawingJobs,Wall.drawing,ite_eq_right h,Wall.features,Wall.rims,Wall.vertices,
      Wall.curves,Wall.verticals,Wall.children,List.length_append,Wall.emit_length,
      slots_cons,records_size,show slots [] = 0 from rfl]
    omega

theorem edge_slots (F : Finset Key) (L : List Feature) :
    slots (L.map (edge F)) ≤ L.length * (2*F.card+1) := by
  induction L with
  | nil => simp [slots]
  | cons f L ih =>
    rw [List.map_cons,slots_cons,List.length_cons,Nat.succ_mul]
    have := edge_size F f
    omega

def jobs (B : Builder Trapezoid) (a : Cursor Trapezoid) : List Job :=
  if a.bound < B.ρ then [points (leafPoints a.active a.id.band.region)]
  else if (a.active.card : ℝ) ≤ a.bound / B.ρ then []
  else keys a.active :: (List.replicate B.t (keys (B.compress a.id a.active).pool) ++
    drawingJobs a.id (B.sample a) ++ (B.plan.cuts a).map (edge a.active))

def outputCap (B : Builder Trapezoid) : ℕ := B.factor * (1+B.t+B.t^2)

def slotCap (B : Builder Trapezoid) : ℕ :=
  2+B.ρ+2*B.ρ^2 + 5+B.t+3*outputCap B

variable {B : Builder Trapezoid} {a : Cursor Trapezoid} {j : ℕ} {S : Finset Key}

theorem outputs_le (hb : Builds B) (hp : Positive S)
    (ha : a ∈ B.plan.level (B.start S) j) :
    (B.plan.cuts a).length + (B.plan.children a).length ≤ outputCap B := by
  unfold outputCap
  exact_mod_cast (Builder.step hb hp (Builder.level_record hb hp ha)).2.2

private theorem split_slots (hb : Builds B)
    (df : B.features = Wall.drawing.features) (dp : B.pieces = Wall.drawing.pieces)
    (hp : Positive S) (ha : a ∈ B.plan.level (B.start S) j)
    (h : ¬ (a.active.card : ℝ) ≤ a.bound / B.ρ) :
    a.active.card + 1 +
      slots (List.replicate B.t (keys (B.compress a.id a.active).pool) ++
        drawingJobs a.id (B.sample a) ++ (B.plan.cuts a).map (edge a.active)) ≤
      slotCap B * (a.active.card+1) := by
  have hr := Builder.level_record hb hp ha
  have pos : Positive a.active := fun k hk =>
    hp k (conflicts_subset (hr.active ▸ hk : k ∈ conflicts S (B.cell a.id)))
  have own : conflicts a.active (B.cell a.id) = a.active := by
    rw [hr.active,conflicts_nested (Set.Subset.refl _)]
  have hn : (0 : ℝ) < a.active.card :=
    lt_of_le_of_lt (by rw [hr.bound]; positivity) (lt_of_not_ge h)
  obtain ⟨_,_,s⟩ := hb.summary a.id a.active pos
    (Finset.card_pos.mp (Nat.cast_pos.mp hn)) own
  have pool := Finset.card_le_card s.pool
  have tot := outputs_le hb hp ha
  have drawn : slots (drawingJobs a.id (B.sample a)) ≤ outputCap B + 4 := by
    have d := drawing_slots a.id (B.sample a)
    simp only [Builder.plan,df,dp,List.length_map] at tot
    exact d.trans (Nat.add_le_add_right tot _)
  have edgeBound := (edge_slots a.active (B.plan.cuts a)).trans
    (Nat.mul_le_mul_right _ (show (B.plan.cuts a).length ≤ outputCap B by omega))
  rw [slots_append,slots_append]
  have hrep : slots (List.replicate B.t (keys (B.compress a.id a.active).pool)) ≤
      B.t * (a.active.card + 1) := by
    simp only [slots,List.map_replicate,List.sum_replicate,smul_eq_mul,keys_size]
    exact Nat.mul_le_mul_left _ (Nat.add_le_add_right pool _)
  calc
    _ ≤ a.active.card+1 + (B.t * (a.active.card+1) + (outputCap B + 4) +
        outputCap B * (2*a.active.card+1)) :=
      Nat.add_le_add_left (Nat.add_le_add (Nat.add_le_add hrep drawn) edgeBound) _
    _ ≤ (5+B.t+3*outputCap B) * (a.active.card+1) := by nlinarith
    _ ≤ _ := Nat.mul_le_mul_right _ (by unfold slotCap; omega)

theorem jobs_le (hb : Builds B)
    (df : B.features = Wall.drawing.features) (dp : B.pieces = Wall.drawing.pieces)
    (hp : Positive S) (hs : S.Nonempty) (hj : j ≤ Nat.log B.ρ S.card)
    (ha : a ∈ B.plan.level (B.start S) j) :
    slots (jobs B a) ≤ slotCap B * (a.active.card + 1) := by
  unfold jobs
  split
  · rename_i h
    have eq := (Trapezoid.leaf_iff hb hp hs hj ha).mp h
    subst j
    have load : B.plan.load S a = a.active.card :=
      congrArg Finset.card (Builder.level_record hb hp ha).active.symm
    have hsmall := (Builder.schedule hb hp hs).leaf_load ha
    rw [load,Nat.cast_lt] at hsmall
    have hl : (leafPoints a.active a.id.band.region).card ≤ 1 + B.ρ + 2 * B.ρ^2 :=
      (Finset.card_filter_le _ _).trans ((card_witnesses_le a.active).trans (by gcongr))
    rw [slots_cons,points_size,show slots [] = 0 from rfl]
    exact le_trans (show _ ≤ slotCap B by unfold slotCap; omega)
      (Nat.le_mul_of_pos_right _ (by omega))
  split
  · exact Nat.zero_le _
  · rename_i h
    rw [slots_cons,keys_size]
    exact split_slots hb df dp hp ha h

/-- Reserve all features and all child lists together on a genuine
split. The traversal can instead construct one list at a time. -/
def waiting (B : Builder Trapezoid) (a : Cursor Trapezoid) : ℕ :=
  if a.bound < B.ρ ∨ (a.active.card : ℝ) ≤ a.bound / B.ρ then 0
  else (B.plan.cuts a).length + ((B.plan.children a).map fun z => z.active.card+1).sum

theorem waiting_le (hb : Builds B) (hp : Positive S)
    (ha : a ∈ B.plan.level (B.start S) j) :
    waiting B a ≤ outputCap B * (a.active.card+1) := by
  have h : ∀ z ∈ B.plan.children a, z.active.card + 1 ≤ a.active.card + 1 := by
    intro z hz
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hz
    exact Nat.add_le_add_right (Finset.card_le_card conflicts_subset) _
  have q := List.sum_le_sum (l := B.plan.children a)
    (f := fun z => z.active.card+1) (g := fun _ => a.active.card+1) h
  rw [List.map_const', List.sum_replicate,smul_eq_mul] at q
  unfold waiting
  split
  · exact Nat.zero_le _
  refine le_trans ?_ (Nat.mul_le_mul_right _ (outputs_le hb hp ha))
  rw [Nat.add_mul]
  exact Nat.add_le_add (Nat.le_mul_of_pos_right _ (by omega)) q

end
end Lumii.PlaneCut.Sort
