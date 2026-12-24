import Lumii.Localize.Trie
import Lumii.Localize.Offsets

/-!
Use the target label at a terminal node, then solve on the actual
displacements. The recursive specification works on records throughout.
Its ordered leaves agree, up to permutations within leaves, with the
conceptual list of all pairs sorted on the snapped keys.
-/

open Lumii.SphereChart Lumii.Driver.Consensus Lumii.ScoreBound Lumii.PlaneCut
namespace Lumii.Localize.Implicit
noncomputable section
open scoped Classical

variable {n : ℕ} (p B : Fin n → Space)

/-- In the target tree this is the unique label stored at a tip.
The default value is immaterial on all paths actually visited. -/
def decode (B : Fin n → Space) (K : Axes) (u : Record n) : Edge n :=
  if h : ∃ e, stem B K e = u then h.choose else (u.1,u.1)

theorem stem_injective (hi : Function.Injective B) (K : Axes) (hk : ∀ j, j ∈ K) :
    Function.Injective (stem B K) := by
  intro e f he
  have h : (K.map fun j => B e.2 j) = K.map fun j => B f.2 j :=
    congrArg (fun u : Record n => u.2) he
  refine Prod.ext (congrArg (fun u : Record n => u.1) he) (hi ?_)
  ext j
  exact List.map_inj_left.mp h j (hk j)

theorem decode_stem (hi : Function.Injective B) (K : Axes) (hk : ∀ j, j ∈ K) :
    Function.LeftInverse (decode B K) (stem B K) := by
  intro e
  have h : ∃ f, stem B K f = stem B K e := ⟨e,rfl⟩
  rw [decode, dite_eq_left h]
  exact stem_injective B hi K hk h.choose_spec

def scan (p B : Fin n → Space) : Axes → Axes → Finset (Record n) → List (List (Edge n))
  | K, [], A => [A.toList.map (decode B K)]
  | K, j :: J, A => (roll p B K j A).flatMap (scan p B (j :: K) J)

def roots (n : ℕ) : Finset (Record n) :=
  Finset.univ.image (fun i : Fin n => (i,[]))

def batches (p B : Fin n → Space) := scan p B [] (List.finRange 3) (roots n)

theorem roots_card (n : ℕ) : (roots n).card = n := by
  rw [roots, Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h),
    Finset.card_univ, Fintype.card_fin]

theorem roots_active (L : List (Edge n)) (ha : ∀ e, e ∈ L) :
    roots n = active B [] L := by
  ext u
  rw [roots, Finset.mem_image, active, List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨i,_,rfl⟩
    exact ⟨(i,i), ha _, rfl⟩
  · rintro ⟨e,_,rfl⟩
    exact ⟨e.1, Finset.mem_univ _, rfl⟩

theorem flat_perm {I R : Type} (L : List R) (f g : R → List (List I))
    (h : ∀ x ∈ L, List.Forall₂ List.Perm (f x) (g x)) :
    List.Forall₂ List.Perm (L.flatMap f) (L.flatMap g) := by
  induction L with
  | nil => exact .nil
  | cons x L ih =>
    rw [List.flatMap_cons, List.flatMap_cons]
    exact List.rel_append (h x List.mem_cons_self)
      (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

theorem scan_perm (hi : Function.Injective B) (K J : Axes)
    (hk : ∀ j, j ∈ K ∨ j ∈ J) (L : List (Edge n)) (hn : L.Nodup) (hf : Full B K L) :
    List.Forall₂ List.Perm (scan p B K J (active B K L)) (leaves (keys p B) J L) := by
  induction J generalizing K L with
  | nil =>
    have hK : ∀ j, j ∈ K := by simpa using hk
    have h : (active B K L).toList.Perm (L.map (stem B K)) :=
      (List.perm_ext_iff_of_nodup (Finset.nodup_toList _)
        (hn.map (stem_injective B hi K hK))).mpr (by simp [active])
    have hm := h.map (decode B K)
    rw [List.map_map, (decode_stem B hi K hK).id, List.map_id] at hm
    exact .cons hm .nil
  | cons j J ih =>
    have he : (fun e => keys p B e j) = key p j ∘ stem B (j :: K) := rfl
    rw [scan, roll_active p B K j L hf, List.flatMap_map, leaves, he]
    apply flat_perm
    intro Y hy
    refine ih (j :: K) ?_ Y (strips_nodup _ _ hn hy) (full_step p B K j L hf hy)
    intro k
    simp only [List.mem_cons]
    specialize hk k
    rw [List.mem_cons] at hk
    tauto

theorem batches_perm (hi : Function.Injective B) (L : List (Edge n)) (hn : L.Nodup)
    (ha : ∀ e, e ∈ L) :
    List.Forall₂ List.Perm (batches p B) (family (keys p B) L) := by
  rw [batches, roots_active B L ha]
  exact scan_perm p B hi [] (List.finRange 3) (fun j => .inr (List.mem_finRange j)) L hn
    (fun _ _ e _ => ha e)

theorem perm_properties {I : Type} {U V : List (List I)}
    (h : List.Forall₂ List.Perm U V) :
    bill 3 U = bill 3 V ∧ (∀ X ∈ U, ∃ Y ∈ V, X.Perm Y) ∧ (∀ Y ∈ V, ∃ X ∈ U, X.Perm Y) := by
  induction h with
  | nil => simp
  | @cons X Y U V hxy _ ih =>
    refine ⟨?_, ?_, ?_⟩
    · simpa only [bill, List.map_cons, List.sum_cons, hxy.length_eq] using
        congrArg ((Y.length+1)^3 + ·) ih.1
    · intro Z hZ
      rcases List.mem_cons.mp hZ with rfl|hs
      · exact ⟨Y,List.mem_cons_self,hxy⟩
      obtain ⟨T,ht,hzt⟩ := ih.2.1 Z hs
      exact ⟨T,List.mem_cons_of_mem _ ht,hzt⟩
    · intro Z hZ
      rcases List.mem_cons.mp hZ with rfl|hs
      · exact ⟨X,List.mem_cons_self,hxy⟩
      obtain ⟨T,ht,htz⟩ := ih.2.2 Z hs
      exact ⟨T,List.mem_cons_of_mem _ ht,htz⟩

theorem batches_bill :
    ∃ C : ℕ, 0 < C ∧ ∀ {n : ℕ} (p q B : Fin n → Space),
      (∀ i j, B i j ≤ q i j ∧ q i j ≤ B i j + 1) → Function.Injective B →
      bill 3 (batches p B) ≤ C * (n^2 + count (shifts p q)) := by
  obtain ⟨C,hC,h⟩ := keys_bill
  refine ⟨C,hC,fun {n} p q B hc hi => ?_⟩
  let L : List (Edge n) := Finset.univ.toList
  have hn : L.Nodup := Finset.nodup_toList _
  rw [(perm_properties (batches_perm p B hi L hn (by simp [L]))).1]
  exact h p q B hc L hn

def solve (p q : Fin n → Space) (U : List (List (Edge n))) : Winner 3 :=
  best (sweep 1 (shifts p q) (fun _ => 1) U (0,-1)) (0,0)

theorem solve_spec (p q B : Fin n → Space) (hp : Separated p) (hq : Separated q)
    (hc : ∀ i j, B i j ≤ q i j ∧ q i j ≤ B i j + 1) (hi : Function.Injective B)
    (U : List (List (Edge n))) (h : List.Forall₂ List.Perm U (batches p B)) :
    let z := solve p q U
    let J := contacts p q z.1
    MatchingAt p q z.1 J ∧ z.2 = (J.card : ℝ) ∧ MatchingOpt p q J.card := by
  intro z J
  let L : List (Edge n) := Finset.univ.toList
  have hn : L.Nodup := Finset.nodup_toList _
  have ha : ∀ e, e ∈ L := by simp [L]
  obtain ⟨_,hUV,hVU⟩ := perm_properties (batches_perm p B hi L hn ha)
  obtain ⟨_,hUB,hBU⟩ := perm_properties h
  have hnodup (X) (hx : X ∈ U) : X.Nodup := by
    obtain ⟨W,hw,hew⟩ := hUB X hx
    obtain ⟨Y,hy,he⟩ := hUV W hw
    exact (hew.trans he).symm.nodup (family_nodup _ _ hn hy)
  have hcover (x : Space) (hx : (contacts p q x).Nonempty) :
      ∃ X ∈ U, ∀ e ∈ contacts p q x, e ∈ X := by
    obtain ⟨Y,hy,hs⟩ := keys_cover p q B hc L ha x hx
    obtain ⟨W,hw,he⟩ := hVU Y hy
    obtain ⟨X,hX,hew⟩ := hBU W hw
    exact ⟨X,hX,fun e he' => (hew.trans he).mem_iff.mpr (hs e he')⟩
  obtain ⟨he,hmax⟩ := sweep_covered 1 (shifts p q) (fun _ => 1)
    (fun _ => zero_le_one) U hnodup hcover
  change z.2 = prize J (fun _ => 1) at he
  have hcount : z.2 = (J.card : ℝ) := by simpa [prize] using he
  refine ⟨contacts_matching hp hq _,hcount,contacts_opt hp hq (t := z.1) fun x => ?_⟩
  have hl : prize (contacts p q x) (fun _ => 1) ≤ z.2 := hmax x
  rw [hcount] at hl
  exact Nat.cast_le.mp (by simpa only [prize,Finset.sum_const, nsmul_eq_mul, mul_one] using hl :
    ((contacts p q x).card : ℝ) ≤ (J.card : ℝ))

def winner (p q B : Fin n → Space) : Winner 3 := solve p q (batches p B)

theorem matching (p q B : Fin n → Space) (hp : Separated p) (hq : Separated q)
    (hc : ∀ i j, B i j ≤ q i j ∧ q i j ≤ B i j + 1) (hi : Function.Injective B) :
    let z := winner p q B
    let J := contacts p q z.1
    MatchingAt p q z.1 J ∧ z.2 = (J.card : ℝ) ∧ MatchingOpt p q J.card := by
  apply solve_spec p q B hp hq hc hi (batches p B)
  generalize batches p B = U
  induction U with
  | nil => exact .nil
  | cons _ _ ih => exact .cons (.refl _) ih

end
end Lumii.Localize.Implicit
