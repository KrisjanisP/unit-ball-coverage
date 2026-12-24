import Lumii.PlaneCut.Trace.Circuit

/-!
The mask generator is a finite tree of list operations. A pivot first
runs its subtree on the square of the current list, then fixes the
second coordinate successively to each possible pivot. Charge both
products, even when the final rows will all be duplicates.
-/

namespace Lumii.PlaneCut.Trace
noncomputable section

inductive Recipe (m : Mode) : (K : Type) → [Channels K] → Type 1 where
  | one {K} [Channels K] (a : Atom m K) : Recipe m K
  | wild {K} [Channels K] : Recipe m K
  | neg {K} [Channels K] (a : Recipe m K) : Recipe m K
  | pair {K} [Channels K] (j : Join) (a b : Recipe m K) : Recipe m K
  | pivot {K} [Channels K] (a : Recipe m (K × K)) : Recipe m K

variable {K : Type} [Channels K] {m : Mode}

namespace Recipe

def build : {K : Type} → [Channels K] → Recipe m K → List K → List (Gate m K)
  | _, _, @Recipe.one _ _ _ g, _ => [g.gate]
  | _, _, @Recipe.wild _ _ _, _ => [.bit true,.bit false]
  | _, _, @Recipe.neg _ _ _ a, L => (a.build L).map Gate.neg
  | _, _, @Recipe.pair _ _ _ j a b, L =>
    (a.build L ×ˢ b.build L).map fun p => Gate.combine j p.1 p.2
  | _, _, @Recipe.pivot _ _ _ a, L =>
    .bit false :: (L ×ˢ a.build (L ×ˢ L)).map fun p => Gate.fix p.1 p.2

def list (a : Recipe m K) (L : List K) := (a.build L).map Gate.holds

theorem list_wild (L : List K) :
    (wild (m := m)).list L = [fun _ => True, fun _ => False] := by
  have f : (Gate.bit (K := K) (m := m) false).holds = fun _ => False := by
    funext; simp [Gate.holds,Gate.read]
  have t : (Gate.bit (K := K) (m := m) true).holds = fun _ => True := by
    funext; simp [Gate.holds,Gate.read]
  simp only [list,build,List.map_cons,List.map_nil,t,f]

theorem list_neg (a : Recipe m K) (L : List K) :
    a.neg.list L = (a.list L).map (fun U k => ¬ U k) := by
  simp [list,build,Function.comp_def,Gate.holds_neg]

private theorem product_pair (j : Join) (A B : List (Gate m K)) :
    ((A ×ˢ B).map (fun p => Gate.combine j p.1 p.2)).map Gate.holds =
      (A.map Gate.holds ×ˢ B.map Gate.holds).map (fun p k => j.prop (p.1 k) (p.2 k)) := by
  induction A with
  | nil => simp
  | cons g A ih =>
    simp only [List.map_cons,List.product_cons,List.map_append,ih]
    simp [Function.comp_def,Gate.holds_pair]

theorem list_pair (j : Join) (a b : Recipe m K) (L : List K) :
    (pair j a b).list L =
      (a.list L ×ˢ b.list L).map (fun p k => j.prop (p.1 k) (p.2 k)) := by
  simp only [list,build,product_pair]

private theorem product_pivot (L : List K) (A : List (Gate m (K × K))) :
    ((L ×ˢ A).map (fun p => Gate.fix p.1 p.2)).map Gate.holds =
      (L ×ˢ A.map Gate.holds).map (fun p k => ¬ p.2 (k,p.1)) := by
  induction L with
  | nil => simp
  | cons k L ih =>
    simp only [List.product_cons,List.map_append,ih]
    simp [Function.comp_def,Gate.holds_fix]

theorem list_pivot (a : Recipe m (K × K)) (L : List K) :
    a.pivot.list L = (fun _ => False) ::
      (L ×ˢ a.list (L ×ˢ L)).map (fun p k => ¬ p.2 (k,p.1)) := by
  simp only [list,build,List.map_cons,product_pivot]
  apply congrArg (· :: _)
  funext
  simp [Gate.holds,Gate.read]

/-- Structural charge for constructing the intermediate lists. One
per recursion node and per mapped entry; each product also pays for
its outer loop, the second list and all the pairs. -/
def cross (n r : ℕ) := (n+1)*(r+1)

def work : {K : Type} → [Channels K] → Recipe m K → List K → ℕ
  | _, _, @Recipe.one _ _ _ _, _ => 2
  | _, _, @Recipe.wild _ _ _, _ => 3
  | _, _, @Recipe.neg _ _ _ a, L => a.work L + (a.build L).length + 1
  | _, _, @Recipe.pair _ _ _ _ a b, L =>
    let s := (a.build L).length
    let t := (b.build L).length
    a.work L + b.work L + cross s t + s*t + 1
  | _, _, @Recipe.pivot _ _ _ a, L =>
    let n := L.length
    let t := (a.build (L ×ˢ L)).length
    a.work (L ×ˢ L) + cross n n + cross n t + n*t + 2

theorem size_work (a : Recipe m K) (L : List K) : (a.build L).length ≤ a.work L := by
  cases a <;> simp only [work,build,List.length_map,List.length_product,List.length_cons,
    List.length_nil] <;> omega

def width : {K : Type} → [Channels K] → Recipe m K → ℕ
  | _, _, @Recipe.one _ _ _ g => g.gate.ticks
  | _, _, @Recipe.wild _ _ _ => 1
  | _, _, @Recipe.neg _ _ _ a => a.width + 1
  | _, _, @Recipe.pair _ _ _ _ a b => a.width + b.width + 1
  | _, _, @Recipe.pivot _ _ _ a => a.width + 2

theorem ticks_le (a : Recipe m K) (L : List K) (g : Gate m K) (h : g ∈ a.build L) :
    g.ticks ≤ a.width := by
  induction a with
  | one a => simp [build] at h; subst g; exact le_rfl
  | wild =>
    simp [build] at h
    rcases h with rfl | rfl <;> exact le_rfl
  | neg a ih =>
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp h
    exact Nat.add_le_add_right (ih L b hb) 1
  | pair j a b ia ib =>
    obtain ⟨⟨u,v⟩,huv,rfl⟩ := List.mem_map.mp h
    obtain ⟨hu,hv⟩ := List.mem_product.mp huv
    exact Nat.add_le_add_right (Nat.add_le_add (ia L u hu) (ib L v hv)) 1
  | pivot a ih =>
    rcases List.mem_cons.mp h with rfl | h
    · simp [Gate.ticks,width]
    obtain ⟨⟨y,v⟩,hyv,rfl⟩ := List.mem_map.mp h
    exact Nat.add_le_add_right (ih _ v (List.mem_product.mp hyv).2) 2

end Recipe
end
end Lumii.PlaneCut.Trace
