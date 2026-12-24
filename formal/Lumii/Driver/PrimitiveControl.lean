import Lumii.Driver.PrimitiveStore

/-!
The ROM alone bounds the possible control values. Count each occurrence of
a block, including both arms of every branch, even if some are unreachable.
-/

namespace Lumii.Driver.Addressed.Primitive
noncomputable section

def Block.nodes : Block → List Block
  | .jump i => [.jump i]
  | .exec op tail => .exec op tail :: tail.nodes
  | .branch c yes no => .branch c yes no :: (yes.nodes ++ no.nodes)

theorem Block.mem_nodes (c : Block) : c ∈ c.nodes := by
  cases c <;> exact List.mem_cons_self

theorem Block.nodes_subset_of_mem {root c : Block} (h : c ∈ root.nodes) :
    c.nodes ⊆ root.nodes := by
  induction root with
  | jump i =>
    simp only [nodes,List.mem_singleton] at h
    subst c
    exact List.Subset.refl _
  | exec op tail ih =>
    rw [nodes,List.mem_cons] at h
    rcases h with rfl | ht
    · exact List.Subset.refl _
    · exact List.subset_cons_of_subset _ (ih ht)
  | branch t yes no hy hn =>
    rw [nodes,List.mem_cons,List.mem_append] at h
    rcases h with rfl | h | h
    · exact List.Subset.refl _
    · exact List.subset_cons_of_subset _ (List.Subset.trans (hy h) (List.subset_append_left ..))
    · exact List.subset_cons_of_subset _ (List.Subset.trans (hn h) (List.subset_append_right ..))

theorem Block.tail_mem_nodes {root tail : Block} {op : Atom}
    (h : exec op tail ∈ root.nodes) : tail ∈ root.nodes :=
  nodes_subset_of_mem h (List.mem_cons_of_mem _ tail.mem_nodes)

theorem Block.arms_mem_nodes {root yes no : Block} {c : Test}
    (h : branch c yes no ∈ root.nodes) : yes ∈ root.nodes ∧ no ∈ root.nodes := by
  have sub := nodes_subset_of_mem h
  exact ⟨sub (List.mem_cons_of_mem _ (List.mem_append_left _ yes.mem_nodes)),
    sub (List.mem_cons_of_mem _ (List.mem_append_right _ no.mem_nodes))⟩

def controls (p : Program) : List (Option Block) :=
  none :: (p.flatMap Block.nodes).map some

theorem some_mem_controls {p : Program} {c : Block} :
    some c ∈ controls p ↔ ∃ root ∈ p, c ∈ root.nodes := by
  simp [controls,List.mem_flatMap]

variable {b : ℕ}

theorem entry_mem (p : Program) (pc : ℕ) (x : Store b) : (entry p pc x).pc ∈ controls p := by
  change p[pc]? ∈ controls p
  cases he : p[pc]? with
  | none => exact List.mem_cons_self
  | some c => exact some_mem_controls.mpr ⟨c,List.mem_of_getElem? he,c.mem_nodes⟩

theorem tick_mem {p : Program} {x : Config b} (h : x.pc ∈ controls p) :
    (tick p x).pc ∈ controls p := by
  unfold tick
  split
  · exact h
  · exact entry_mem ..
  · split
    · rename_i he _
      rw [he] at h
      obtain ⟨root,hr,hc⟩ := some_mem_controls.mp h
      exact some_mem_controls.mpr ⟨root,hr,Block.tail_mem_nodes hc⟩
    · exact h
  · rename_i he
    rw [he] at h
    obtain ⟨root,hr,hc⟩ := some_mem_controls.mp h
    obtain ⟨hy,hn⟩ := Block.arms_mem_nodes hc
    refine some_mem_controls.mpr ⟨root,hr,?_⟩
    split
    · exact hy
    · exact hn

theorem reachable_control (p : Program) (pc : ℕ) (x : Store b) (i : ℕ) :
    ((tick p)^[i] (entry p pc x)).pc ∈ controls p := by
  induction i with
  | zero => exact entry_mem p pc x
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact tick_mem ih

theorem Block.nodes_length_le (c : Block) {h : ℕ} (hc : c.height ≤ h) :
    c.nodes.length ≤ 2^h - 1 := by
  suffices c.nodes.length + 1 ≤ 2^c.height by
    have := this.trans (Nat.pow_le_pow_right (by decide) hc)
    omega
  clear hc
  induction c with
  | jump i => simp [nodes,height]
  | exec op tail ih =>
    rw [nodes,List.length_cons,height,Nat.add_comm 1,pow_succ]
    omega
  | branch t yes no hy hn =>
    have hyes := hy.trans (Nat.pow_le_pow_right (by decide) (le_max_left _ no.height))
    have hno := hn.trans (Nat.pow_le_pow_right (by decide) (le_max_right yes.height _))
    rw [nodes,List.length_cons,List.length_append,height,Nat.add_comm 1,pow_succ]
    omega

theorem controls_length_le (p : Program) {h : ℕ} (hp : ∀ c ∈ p, c.height ≤ h) :
    (controls p).length ≤ 1 + p.length * (2^h - 1) := by
  rw [controls,List.length_cons,List.length_map,Nat.add_comm _ 1]
  apply Nat.add_le_add_left
  induction p with
  | nil => simp
  | cons c p ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add (ih fun d hd => hp d (List.mem_cons_of_mem _ hd))
      (c.nodes_length_le (hp c List.mem_cons_self))

end
end Lumii.Driver.Addressed.Primitive
