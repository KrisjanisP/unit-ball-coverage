import Lumii.Localize.Snap
import Lumii.Localize.Windows

/-! Snap sorted coordinates in one pass. Equality at the cutoff keeps the old anchor. -/

open Lumii.ScoreBound
namespace Lumii.Localize
noncomputable section
open scoped Classical

variable {I : Type} {n : ℕ}

def greedyTail (v : I → ℝ) : ℝ → List I → List (I × ℝ)
  | _, [] => []
  | b, i :: L =>
    let c := if v i ≤ b + 1 then b else v i
    (i, c) :: greedyTail v c L

def greedy (v : I → ℝ) (L : List I) : List (I × ℝ) :=
  match ordered v L with
  | [] => []
  | i :: T => (i, v i) :: greedyTail v (v i) T

theorem greedy_labels (v : I → ℝ) (L : List I) :
    (greedy v L).map Prod.fst = ordered v L := by
  have tail (b : ℝ) (T : List I) : (greedyTail v b T).map Prod.fst = T := by
    induction T generalizing b with
    | nil => rfl
    | cons i T ih => simp only [greedyTail, List.map_cons, ih]
  unfold greedy
  cases ordered v L <;> simp only [List.map_nil, List.map_cons, tail]

theorem greedy_perm (v : I → ℝ) (L : List I) : ((greedy v L).map Prod.fst).Perm L := by
  rw [greedy_labels]
  exact ordered_perm v L

/-- Every anchor is an input coordinate. In output order, anchors either agree
or increase by strictly more than one, even across nonadjacent records. -/
theorem greedy_spec (v : I → ℝ) (L : List I) :
    (∀ p ∈ greedy v L, p.2 ≤ v p.1 ∧ v p.1 ≤ p.2 + 1 ∧ ∃ j ∈ L, p.2 = v j) ∧
    (greedy v L).Pairwise (fun p r => p.2 = r.2 ∨ p.2 + 1 < r.2) := by
  have tail (i : I) (b : ℝ) (T : List I) (hsub : i :: T ⊆ L)
      (hs : (i :: T).Pairwise (fun x y => v x ≤ v y))
      (hb : b ≤ v i ∧ v i ≤ b + 1 ∧ ∃ j ∈ L, b = v j) :
      (∀ p ∈ (i, b) :: greedyTail v b T,
        p.2 ≤ v p.1 ∧ v p.1 ≤ p.2 + 1 ∧ ∃ j ∈ L, p.2 = v j) ∧
      ((i, b) :: greedyTail v b T).Pairwise (fun p r => p.2 = r.2 ∨ p.2 + 1 < r.2) := by
    induction T generalizing i b with
    | nil => simpa [greedyTail] using hb
    | cons j T ih =>
      let c := if v j ≤ b + 1 then b else v j
      have hsub' : j :: T ⊆ L := fun _ hx => hsub (List.mem_cons_of_mem _ hx)
      have hstep : (b = c ∨ b + 1 < c) ∧
          (c ≤ v j ∧ v j ≤ c + 1 ∧ ∃ x ∈ L, c = v x) := by
        unfold c
        split
        · exact ⟨Or.inl rfl, hb.1.trans ((List.pairwise_cons.mp hs).1 _ List.mem_cons_self),
            by assumption, hb.2.2⟩
        · exact ⟨Or.inr (lt_of_not_ge (by assumption)), le_rfl, by linarith,
            j, hsub' List.mem_cons_self, rfl⟩
      obtain ⟨hm, hp⟩ := ih j c hsub' hs.of_cons hstep.2
      rw [greedyTail]
      refine ⟨?_, List.pairwise_cons.mpr ⟨?_, hp⟩⟩
      · intro p h
        rcases List.mem_cons.mp h with rfl | h
        · exact hb
        · exact hm p h
      · intro p h
        have hcp : c = p.2 ∨ c + 1 < p.2 := by
          rcases List.mem_cons.mp h with rfl | h
          · exact Or.inl rfl
          · exact (List.pairwise_cons.mp hp).1 _ h
        change b = p.2 ∨ b + 1 < p.2
        rcases hstep.1 with he | hlt
        · rwa [he]
        · right
          rcases hcp with he | hlt' <;> linarith
  have hp := ordered_perm v L
  have hs := ordered_sorted v L
  unfold greedy
  cases h : ordered v L with
  | nil => simp
  | cons i T =>
    rw [h] at hp hs
    exact tail i (v i) T hp.subset hs ⟨le_rfl, by linarith, i, hp.subset List.mem_cons_self, rfl⟩

theorem greedy_gap (v : I → ℝ) (L : List I) {p r : I × ℝ}
    (hp : p ∈ greedy v L) (hr : r ∈ greedy v L) (hlt : p.2 < r.2) : p.2 + 1 < r.2 := by
  have hs := (greedy_spec v L).2
  let R := fun x y : I × ℝ => x.2 < y.2 → x.2 + 1 < y.2
  have h : (greedy v L).Pairwise R := hs.imp fun h lt => h.resolve_left lt.ne
  have h' : (greedy v L).Pairwise (flip R) := by
    apply hs.imp
    intro x y hxy hlt'
    rcases hxy with he | hlt'' <;> linarith
  exact List.Pairwise.forall_of_forall_of_flip (fun _ _ lt => (lt_irrefl _ lt).elim)
    h h' hp hr hlt

private theorem greedy_function (v : Fin n → ℝ) :
    ∃ b : Fin n → ℝ, (∀ i, b i ≤ v i ∧ v i ≤ b i + 1) ∧
      (∀ i j, b i < b j → b i + 1 < b j) ∧
      (ordered v (List.finRange n)).map (fun i => (i, b i)) = greedy v (List.finRange n) := by
  let L := List.finRange n
  have hp := greedy_perm v L
  have hn := hp.nodup_iff.mpr (List.nodup_finRange n)
  have total (i : Fin n) : ∃ a : ℝ, (i, a) ∈ greedy v L := by
    obtain ⟨⟨j, a⟩, h, rfl⟩ := List.mem_map.mp (hp.mem_iff.mpr (List.mem_finRange i))
    exact ⟨a, h⟩
  choose b hb using total
  refine ⟨b, ?_, fun i j => greedy_gap v L (hb i) (hb j), ?_⟩
  · intro i
    have h := (greedy_spec v L).1 _ (hb i)
    exact ⟨h.1, h.2.1⟩
  · rw [← greedy_labels, List.map_map]
    refine Eq.trans ?_ (List.map_id' _)
    exact List.map_congr_left fun p h => List.inj_on_of_nodup_map hn (hb p.1) h rfl

theorem greedy_separated (q : Fin n → Point 3)
    (hq : ∀ i j, i ≠ j → 2 < dist (q i) (q j)) :
    ∃ B : Fin n → Point 3, (∀ i k, B i k ≤ q i k ∧ q i k ≤ B i k + 1) ∧
      (∀ i j k, B i k < B j k → B i k + 1 < B j k) ∧ Function.Injective B ∧
      ∀ k, (ordered (fun i => q i k) (List.finRange n)).map (fun i => (i, B i k)) =
        greedy (fun i => q i k) (List.finRange n) := by
  choose b hb hsep hout using fun k : Fin 3 => greedy_function (fun i => q i k)
  let B : Fin n → Point 3 := fun i => WithLp.toLp 2 (fun k => b k i)
  exact ⟨B, fun i k => hb k i, fun i j k => hsep k i j,
    snap_injective q B hq (fun i k => hb k i), hout⟩

end
end Lumii.Localize
