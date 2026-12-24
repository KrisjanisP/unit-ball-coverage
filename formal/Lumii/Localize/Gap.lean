import Lumii.Localize.Windows
import Lumii.Localize.Search

/-!
Stability at normalized radius one. Test the two cutoffs only against
rows of the current suffix, and recurse only on strips of the original
input. The perturbed scan may change its order and its minimizing label.
-/

open Lumii.ScoreBound
namespace Lumii.Localize

variable {I : Type} {D : ℕ}

/-- Gaps at the successive minima of one sorted scan. -/
def windowGaps (δ : ℝ) (v : I → ℝ) : List I → Prop
  | [] => True
  | i :: L =>
    (∀ k ∈ i :: L, 2 * δ < |v k - (v i + 2)| ∧ 2 * δ < |v k - (v i + 4)|) ∧
      windowGaps δ v (rest v i L)
termination_by L => L.length
decreasing_by exact Nat.lt_succ_of_le (rest_length v i L)

/-- Gaps along the actual recursion tree for the coordinates in `J`. -/
def leafGaps (δ : ℝ) (p : I → Point D) : List (Fin D) → List I → Prop
  | [], _ => True
  | j :: J, L =>
    windowGaps δ (fun i => p i j) (ordered (fun i => p i j) L) ∧
      ∀ X ∈ strips (fun i => p i j) L, leafGaps δ p J X

def familyGaps (δ : ℝ) (p : I → Point D) (L : List I) : Prop :=
  leafGaps δ p (List.finRange D) L

private theorem head_min (v : I → ℝ) {i k : I} {L : List I}
    (hs : (i :: L).Pairwise (fun i j => v i ≤ v j)) (hk : k ∈ i :: L) :
    v i ≤ v k := by
  rcases List.mem_cons.mp hk with rfl | hk
  · exact le_rfl
  · exact (List.pairwise_cons.mp hs).1 _ hk

private theorem threshold_iff {a b x y t δ : ℝ} (hδ : 0 ≤ δ)
    (hab : |a - b| ≤ δ) (hxy : |x - y| ≤ δ) (hg : 2 * δ < |x - (a + t)|) :
    x ≤ a + t ↔ y ≤ b + t := by
  obtain ⟨ha, hb⟩ := abs_le.mp hab
  obtain ⟨hx, hy⟩ := abs_le.mp hxy
  rcases lt_abs.mp hg with h | h
  · exact iff_of_false (by linarith) (by linarith)
  · exact iff_of_true (by linarith) (by linarith)

private theorem front_iff (v : I → ℝ) {i k : I} {L : List I}
    (hs : (i :: L).Pairwise (fun i j => v i ≤ v j)) :
    k ∈ front v i L ↔ k ∈ i :: L ∧ v k ≤ v i + 4 :=
  ⟨fun hk => ⟨(front_sublist v i L).subset hk, front_le v hk⟩,
    fun hk => mem_front v hs hk.1 hk.2⟩

private theorem rest_iff (v : I → ℝ) {i k : I} {L : List I}
    (hs : (i :: L).Pairwise (fun i j => v i ≤ v j)) :
    k ∈ rest v i L ↔ k ∈ i :: L ∧ ¬ v k ≤ v i + 2 :=
  ⟨fun hk => ⟨(rest_sublist v i L).subset hk, (drop_gt v (v i + 2) hs.of_cons hk).not_ge⟩,
    fun hk => mem_rest v hk.1 (lt_of_not_ge hk.2)⟩

theorem windows_stable (v w : I → ℝ) {δ : ℝ} (hδ : 0 ≤ δ)
    (hvw : ∀ i, |v i - w i| ≤ δ) {L M : List I}
    (hv : L.Pairwise (fun i j => v i ≤ v j)) (hw : M.Pairwise (fun i j => w i ≤ w j))
    (hn : L.Nodup) (hp : L.Perm M) (hg : windowGaps δ v L) :
    List.Forall₂ List.Perm (windows v L) (windows w M) := by
  induction L using windows.induct v generalizing M with
  | case1 =>
    rw [← hp.nil_eq, windows, windows]
    exact .nil
  | case2 i L ih =>
    cases M with
    | nil => exact absurd hp.eq_nil (List.cons_ne_nil _ _)
    | cons j M =>
      rw [windowGaps] at hg
      have hmin : |v i - w j| ≤ δ := by
        have hi := head_min w hw (hp.mem_iff.mp (List.mem_cons_self (a := i)))
        have hj := head_min v hv (hp.mem_iff.mpr (List.mem_cons_self (a := j)))
        exact abs_le.mpr ⟨by linarith [(abs_le.mp (hvw i)).1],
          by linarith [(abs_le.mp (hvw j)).2]⟩
      have hm := hp.nodup hn
      have hr : (rest v i L).Perm (rest w j M) := by
        refine (List.perm_ext_iff_of_nodup ((rest_sublist v i L).nodup hn)
          ((rest_sublist w j M).nodup hm)).mpr fun k => ?_
        rw [rest_iff v hv, rest_iff w hw, ← hp.mem_iff]
        exact and_congr_right fun hk =>
          not_congr (threshold_iff hδ hmin (hvw k) (hg.1 k hk).1)
      rw [windows, windows]
      refine .cons ?_ (ih (hv.sublist (rest_sublist v i L)) (hw.sublist (rest_sublist w j M))
        ((rest_sublist v i L).nodup hn) hr hg.2)
      refine (List.perm_ext_iff_of_nodup ((front_sublist v i L).nodup hn)
        ((front_sublist w j M).nodup hm)).mpr fun k => ?_
      rw [front_iff v hv, front_iff w hw, ← hp.mem_iff]
      exact and_congr_right fun hk =>
        threshold_iff hδ hmin (hvw k) (hg.1 k hk).2

private theorem flatMap_perm {U V : List (List I)} {f g : List I → List (List I)}
    (h : List.Forall₂ List.Perm U V)
    (hc : ∀ X ∈ U, ∀ Y, X.Perm Y → List.Forall₂ List.Perm (f X) (g Y)) :
    List.Forall₂ List.Perm (U.flatMap f) (V.flatMap g) := by
  induction h with
  | nil => exact .nil
  | cons hxy _ ih =>
    rw [List.flatMap_cons, List.flatMap_cons]
    exact List.rel_append (hc _ List.mem_cons_self _ hxy)
      (ih fun X hx => hc X (List.mem_cons_of_mem _ hx))

theorem leaves_stable (p q : I → Point D) {δ : ℝ} (hδ : 0 ≤ δ)
    (hpq : ∀ i j, |p i j - q i j| ≤ δ) (J : List (Fin D)) {L M : List I}
    (hn : L.Nodup) (hp : L.Perm M) (hg : leafGaps δ p J L) :
    List.Forall₂ List.Perm (leaves p J L) (leaves q J M) := by
  induction J generalizing L M with
  | nil => exact .cons hp .nil
  | cons j J ih =>
    rw [leafGaps] at hg
    rw [leaves, leaves]
    let v := fun i => p i j
    let w := fun i => q i j
    have hs := windows_stable v w hδ (fun i => hpq i j)
      (ordered_sorted v L) (ordered_sorted w M) ((ordered_perm v L).symm.nodup hn)
      ((ordered_perm v L).trans (hp.trans (ordered_perm w M).symm)) hg.1
    exact flatMap_perm hs fun X hx _ hxy =>
      ih (strips_nodup v L hn hx) hxy (hg.2 X hx)

/-- The sequence of label sets, with repetitions, and its mass are unchanged. -/
theorem family_stable [DecidableEq I] (p q : I → Point D) (L : List I)
    {δ : ℝ} (hδ : 0 ≤ δ) (hpq : ∀ i j, |p i j - q i j| ≤ δ)
    (hn : L.Nodup) (hg : familyGaps δ p L) :
    (family p L).map List.toFinset = (family q L).map List.toFinset ∧
      mass D (family p L) = mass D (family q L) := by
  have hs : List.Forall₂ List.Perm (family p L) (family q L) :=
    leaves_stable p q hδ hpq (List.finRange D) hn (List.Perm.refl L) hg
  generalize family p L = U, family q L = V at hs ⊢
  unfold mass
  induction hs with
  | nil => exact ⟨rfl, rfl⟩
  | @cons X Y U V hxy _ ih =>
    have he : X.toFinset = Y.toFinset := by
      ext i
      simp only [List.mem_toFinset, hxy.mem_iff]
    exact ⟨by rw [List.map_cons, List.map_cons, he, ih.1],
      by simp only [List.map_cons, List.sum_cons, hxy.length_eq, ih.2]⟩

end Lumii.Localize
