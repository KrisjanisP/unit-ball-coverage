import Lumii.Localize.Groups
import Lumii.Localize.Span
import Lumii.StereographicCaps

/-!
Group displacements by source and by the target coordinates read so far.
The list of coordinates records a path in the shared target tree, newest
coordinate first. A record represents all target labels below that path.
`next` and `roll` specify sets and order; evaluating these specifications
by enumerating their full lists would use extra space.
-/

open Lumii.SphereChart
namespace Lumii.Localize.Implicit
noncomputable section
open scoped Classical

abbrev Edge (n : ℕ) := Fin n × Fin n
abbrev Record (n : ℕ) := Fin n × List ℝ
abbrev Axes := List (Fin 3)

variable {n : ℕ}

def stem (B : Fin n → Space) (K : Axes) (e : Edge n) : Record n :=
  (e.1, K.map fun j => B e.2 j)

def active (B : Fin n → Space) (K : Axes) (L : List (Edge n)) : Finset (Record n) :=
  (L.map (stem B K)).toFinset

def Full (B : Fin n → Space) (K : Axes) (L : List (Edge n)) : Prop :=
  ∀ e ∈ L, ∀ f, stem B K e = stem B K f → f ∈ L

def up (u : Record n) : Record n := (u.1, u.2.tail)

def value (p : Fin n → Space) (j : Fin 3) (u : Record n) : ℝ :=
  u.2.headD 0 - p u.1 j

/-- In units of two thirds, the windows of widths six and three
become the same four and two used by the explicit-site solver. -/
def key (p : Fin n → Space) (j : Fin 3) (u : Record n) : ℝ :=
  2 / 3 * value p j u

def children (B : Fin n → Space) (K : Axes) (j : Fin 3) (u : Record n) :
    Finset (Record n) :=
  (Finset.univ.filter fun i => stem B K (u.1, i) = u).image
    (fun i => stem B (j :: K) (u.1, i))

def next (B : Fin n → Space) (K : Axes) (j : Fin 3) (A : Finset (Record n)) :=
  A.biUnion (children B K j)

def roll (p B : Fin n → Space) (K : Axes) (j : Fin 3) (A : Finset (Record n)) :=
  (strips (key p j) (next B K j A).toList).map List.toFinset

variable (p B : Fin n → Space) (K : Axes) (j : Fin 3)

theorem mem_children (u v : Record n) :
    v ∈ children B K j u ↔ up v = u ∧ ∃ e, stem B (j :: K) e = v := by
  constructor
  · intro h
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
    exact ⟨(Finset.mem_filter.mp hi).2, (u.1, i), rfl⟩
  · rintro ⟨rfl,e,rfl⟩
    exact Finset.mem_image.mpr ⟨e.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩, rfl⟩

theorem disjoint_children {u v : Record n} (h : u ≠ v) :
    Disjoint (children B K j u) (children B K j v) := by
  refine Finset.disjoint_left.mpr fun w hw hw' => h ?_
  exact ((mem_children B K j u w).mp hw).1.symm.trans ((mem_children B K j v w).mp hw').1

theorem next_active (L : List (Edge n)) (hf : Full B K L) :
    next B K j (active B K L) = active B (j :: K) L := by
  ext v
  rw [next, Finset.mem_biUnion, active, active, List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨u,hu,hv⟩
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hu)
    obtain ⟨hs,f,rfl⟩ := (mem_children ..).mp hv
    exact ⟨f, hf e he f hs.symm, rfl⟩
  · rintro ⟨e,he,rfl⟩
    exact ⟨stem B K e, List.mem_toFinset.mpr (List.mem_map.mpr ⟨e,he,rfl⟩),
      (mem_children ..).mpr ⟨rfl,e,rfl⟩⟩

/-- Each child represents whole subtrees, including through tied cutoffs. -/
theorem full_step (L : List (Edge n)) (hf : Full B K L)
    {Y : List (Edge n)} (hy : Y ∈ strips (key p j ∘ stem B (j :: K)) L) :
    Full B (j :: K) Y := by
  intro e he f heq
  have hl := hf e (strips_subset _ _ hy he) f (congrArg up heq)
  exact strips_tied _ _ hy he hl (congrArg (key p j) heq)

theorem roll_active (L : List (Edge n)) (hf : Full B K L) :
    roll p B K j (active B K L) =
      (strips (key p j ∘ stem B (j :: K)) L).map (active B (j :: K)) := by
  unfold roll strips
  refine (grouped_strips (stem B (j :: K)) (key p j) L _ (ordered_sorted ..) ?_).symm
  rw [next_active B K j L hf]
  ext u
  rw [List.mem_toFinset, List.mem_toFinset, (ordered_perm ..).mem_iff, Finset.mem_toList,
    active, List.mem_toFinset]

/-- Equality of window sets only needs the support of a sorted stream.
Charging its length also requires a separate no-duplicates argument. -/
theorem roll_merge (A : Finset (Record n)) (M : List (Record n))
    (hs : M.Pairwise (fun u v => key p j u ≤ key p j v)) (he : M.toFinset = next B K j A) :
    roll p B K j A = (windows (key p j) M).map List.toFinset := by
  have hh := grouped_strips id (key p j) (next B K j A).toList M hs
    (by simp [he])
  simpa only [roll, Function.comp_id, List.map_id] using hh

theorem width_step (hg : ∀ i k j, B i j < B k j → B i j + 1 < B k j)
    (A : Finset (Record n)) {X} (hx : X ∈ roll p B K j A) :
    X.card ≤ 6 * A.card := by
  obtain ⟨Y,hy,rfl⟩ := List.mem_map.mp hx
  obtain ⟨_,_,a,ha⟩ := strips_mem _ _ hy
  have hmem (v : Record n) (hv : v ∈ Y.toFinset) :
      up v ∈ A ∧ ∃ e, stem B (j :: K) e = v := by
    have h := Finset.mem_toList.mp (strips_subset _ _ hy (List.mem_toFinset.mp hv))
    obtain ⟨u,hu,hw⟩ := Finset.mem_biUnion.mp h
    obtain ⟨rfl,he⟩ := (mem_children ..).mp hw
    exact ⟨hu,he⟩
  refine (stream_bound Y.toFinset up (value p j) (3/2*a) ?_ ?_).trans
    (Nat.mul_le_mul_left _ (Finset.card_le_card ?_))
  · intro v hv
    obtain ⟨lo,hi⟩ := ha v (List.mem_toFinset.mp hv)
    unfold key at lo hi
    constructor <;> linarith
  · intro v hv w hw he hne
    obtain ⟨e,rfl⟩ := (hmem v hv).2
    obtain ⟨f,rfl⟩ := (hmem w hw).2
    change stem B K e = stem B K f at he
    have hfst : e.1 = f.1 := congrArg (fun r : Record n => r.1) he
    change B e.2 j - p e.1 j + 1 < B f.2 j - p f.1 j ∨
      B f.2 j - p f.1 j + 1 < B e.2 j - p e.1 j
    rw [hfst]
    rcases lt_trichotomy (B e.2 j) (B f.2 j) with h|h|h
    · exact Or.inl (by linarith [hg _ _ _ h])
    · exact absurd (show stem B (j :: K) e = stem B (j :: K) f from
        congrArg₂ (fun (t : Record n) s => (t.1,s :: t.2)) he h) hne
    · exact Or.inr (by linarith [hg _ _ _ h])
  · intro u hu
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hu
    exact (hmem v hv).1

end
end Lumii.Localize.Implicit
