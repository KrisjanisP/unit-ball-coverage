import Lumii.PlaneCut.Preprocess
import Lumii.PlaneCut.Ram.Conflict

/-!
An active list stores each centre, squared radius and the two side weights
together. The key view is a projection with a uniqueness proof, so forming
it does not call a duplicate eliminator. The weight functions in `Agrees`
are proof parameters only.
-/

open Lumii.SphereChart Lumii.PlanarCandidates

namespace Lumii.PlaneCut.Input
noncomputable section
open scoped Classical

def Row.pay (r : Row) (x : Plane) : ℝ := Ram.pay r x

structure Block where
  data : List Row
  distinct : (data.map Row.key).Nodup

namespace Block

def ofList (L : List Row) : Block := ⟨(group L).1,group_keys_nodup L⟩

variable (D : Block)

theorem nodup : D.data.Nodup := D.distinct.of_map _

def entries : Finset Row := ⟨D.data,D.nodup⟩
def keys : Finset Key := ⟨D.data.map Row.key,D.distinct⟩

theorem keys_eq : D.keys = (D.data.map Row.key).toFinset := by
  ext k
  exact List.mem_toFinset.symm

theorem keys_card : D.keys.card = D.data.length := by
  rw [keys_eq, List.toFinset_card_of_nodup D.distinct, List.length_map]

theorem entries_image : D.entries.image Row.key = D.keys := by
  ext k
  exact Finset.mem_image.trans List.mem_map.symm

theorem inj : Set.InjOn Row.key (↑D.entries : Set Row) := by
  intro r hr s hs eq
  exact (List.nodup_map_iff_inj_on D.nodup).mp D.distinct r hr s hs eq

def Agrees (w v : Weight) := ∀ r ∈ D.data, r.inside = w r.key ∧ r.outside = v r.key

/-- The first-match functions here specify the two fields for a proof;
the traversal itself never calls them. -/
theorem agrees_lookup : D.Agrees (lookup Row.inside D.data) (lookup Row.outside D.data) := by
  intro r hr
  have h : D.data.find? (fun y => decide (y.key = r.key)) = some r := by
    cases he : D.data.find? (fun y => decide (y.key = r.key)) with
    | none => exact ((List.find?_eq_none.mp he) r hr (by simp)).elim
    | some s =>
      have hkey : s.key = r.key := by simpa using List.find?_some he
      exact congrArg some ((List.nodup_map_iff_inj_on D.nodup).mp D.distinct s
        (List.mem_of_find?_eq_some he) r hr hkey)
  simp [lookup,h]

variable {D} {w v : Weight}

theorem Agrees.pay (h : D.Agrees w v) {r : Row} (hr : r ∈ D.data) (x : Plane) :
    r.pay x = contrib w v r.key x := by
  obtain ⟨hi,ho⟩ := h r hr
  rw [contrib,Row.pay,Ram.pay_eq,hi,ho]

def score (D : Block) (x : Plane) : ℝ := (D.data.map (·.pay x)).sum

theorem sum_keys (D : Block) (f : Row → ℝ) (g : Key → ℝ)
    (h : ∀ r ∈ D.data, f r = g r.key) : (D.data.map f).sum = ∑ k ∈ D.keys, g k := by
  rw [keys_eq, List.sum_toFinset g D.distinct, List.map_map]
  exact congrArg List.sum (List.map_congr_left h)

theorem Agrees.score (h : D.Agrees w v) (x : Plane) :
    D.score x = realScore D.keys w v x :=
  sum_keys D _ (fun k => contrib w v k x) (fun _ hr => h.pay hr x)

def bound (D : Block) : ℝ :=
  1 + D.data.foldr (fun r b =>
    max (Real.sqrt (r.key.1 0 ^ 2 + r.key.1 1 ^ 2) + Real.sqrt r.key.2) b) 0

private theorem fold_max (L : List Row) (f : Key → ℝ) :
    L.foldr (fun r b => max (f r.key) b) 0 =
      (Insert.insert 0 ((L.map Row.key).toFinset.image f) : Finset ℝ).max' (by simp) := by
  induction L with
  | nil => simp
  | cons r L ih =>
    simp only [List.foldr_cons,ih,List.map_cons,List.toFinset_cons,Finset.image_insert]
    simp only [Finset.insert_comm (0 : ℝ) (f r.key)]
    exact (Finset.max'_insert _ _ (by simp)).symm

theorem bound_eq (D : Block) : D.bound = boxRadius D.keys := by
  have he (k : Key) : Real.sqrt (k.1 0 ^ 2 + k.1 1 ^ 2) = ‖k.1‖ := by
    rw [← norm_sq_plane,Real.sqrt_sq (norm_nonneg _)]
  simp only [bound,he,boxRadius,keys_eq]
  exact congrArg (1 + ·) (fold_max D.data fun k => ‖k.1‖ + Real.sqrt k.2)

/-- A single pass per child. A discarded row pays once at the probe. -/
def classify (c : Trapezoid) : List Row → List Row × ℝ
  | [] => ([],0)
  | r :: L =>
    let tail := classify c L
    if Ram.Conflict.check c r.key then (r :: tail.1,tail.2)
    else (tail.1,r.pay c.band.probe + tail.2)

theorem classify_eq (c : Trapezoid) (L : List Row) :
    classify c L =
      (L.filter (fun r => decide (c.reaches r.key)),
       (L.map (fun r => if c.reaches r.key then 0 else r.pay c.band.probe)).sum) := by
  induction L with
  | nil => rfl
  | cons r L ih =>
    by_cases hr : c.reaches r.key <;> simp [classify,Ram.Conflict.check_iff,hr,ih]

theorem retained (c : Trapezoid) (D : Block) : (classify c D.data).1.Sublist D.data := by
  rw [classify_eq]
  exact List.filter_sublist

def scan (D : Block) (c : Trapezoid) : Block × ℝ :=
  let next := classify c D.data
  (⟨next.1,D.distinct.sublist ((retained c D).map _)⟩,next.2)

theorem Agrees.scan (h : D.Agrees w v) (c : Trapezoid) :
    (D.scan c).1.Agrees w v ∧
      ((D.scan c).1.keys, (D.scan c).2) = c.scan D.keys w v := by
  refine ⟨fun _ hr => h _ ((retained c D).subset hr),Prod.ext ?_ ?_⟩
  · ext k
    change k ∈ (classify c D.data).1.map Row.key ↔ k ∈ D.keys.filter c.reaches
    simp only [keys_eq,Finset.mem_filter,List.mem_toFinset,
      classify_eq,List.mem_map,List.mem_filter,decide_eq_true_eq]
    constructor
    · rintro ⟨r,⟨hr,ht⟩,rfl⟩
      exact ⟨⟨r,hr,rfl⟩,ht⟩
    · rintro ⟨⟨r,hr,rfl⟩,ht⟩
      exact ⟨r,⟨hr,ht⟩,rfl⟩
  · change (classify c D.data).2 =
      realScore (D.keys.filter (fun k => ¬c.reaches k)) w v c.band.probe
    rw [classify_eq,realScore,Finset.sum_filter]
    apply sum_keys
    intro r hr
    rw [h.pay hr]
    by_cases hr' : c.reaches r.key <;> simp only [hr',contrib,not_true_eq_false,not_false_eq_true,
      ↓reduceIte]

end Block
end
end Lumii.PlaneCut.Input
