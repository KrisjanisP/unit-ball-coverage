import Lumii.Localize.Tournament

/-! Fill a perfect tournament in input order. Each subtree returns the
unconsumed runs, so a branch never scans the input to find its midpoint. -/

namespace Lumii.Localize.Tournament
noncomputable section
open scoped Classical

variable {I : Type} (v : I → ℝ)

def fill : ℕ → List (List I) → Tree I × List (List I)
  | 0, [] => (.leaf [], [])
  | 0, s :: R => (.leaf s, R)
  | h + 1, R =>
    let l := fill h R
    let r := fill h l.2
    (pair v l.1 r.1, r.2)

def tree (R : List (List I)) : Tree I :=
  (fill v (Nat.log 2 R.length + 1) R).1

private theorem pair_sorted {l r : Tree I}
    (hl : (menu v l).Pairwise (fun i j => v i ≤ v j))
    (hr : (menu v r).Pairwise (fun i j => v i ≤ v j)) :
    (menu v (pair v l r)).Pairwise (fun i j => v i ≤ v j) := by
  simpa only [pair, menu, decide_eq_true_eq] using List.pairwise_merge
    (le := fun i j => decide (v i ≤ v j))
    (fun _ _ _ hab hbc => decide_eq_true (le_trans (of_decide_eq_true hab)
      (of_decide_eq_true hbc)))
    (fun i j => by simpa only [Bool.or_eq_true, decide_eq_true_eq] using le_total (v i) (v j))
    (menu v l) (menu v r) (by simpa only [decide_eq_true_eq] using hl)
    (by simpa only [decide_eq_true_eq] using hr)

private theorem fill_spec (h : ℕ) (R : List (List I))
    (hs : ∀ s ∈ R, s.Pairwise (fun i j => v i ≤ v j)) :
    let p := fill v h R
    p.2 = R.drop (2 ^ h) ∧ Valid v p.1 ∧
    (menu v p.1 ++ p.2.flatten).Perm R.flatten ∧
    (menu v p.1).Pairwise (fun i j => v i ≤ v j) ∧
    height p.1 = h ∧ nodes p.1 + 1 = 2 * 2 ^ h := by
  induction h generalizing R with
  | zero =>
    cases R with
    | nil => simp [fill, Valid, menu, height, nodes]
    | cons s R => simp [fill, Valid, menu, height, nodes, hs s (by simp)]
  | succ h ih =>
    obtain ⟨dl,vl,pl,sl,hl,nl⟩ := ih R hs
    obtain ⟨dr,vr,pr,sr,hr,nr⟩ := ih (fill v h R).2 (by
      rw [dl]
      exact fun s hmem => hs s (List.mem_of_mem_drop hmem))
    simp only [fill]
    refine ⟨?_,pair_valid v vl vr,?_,pair_sorted v sl sr,?_,?_⟩
    · rw [dr,dl,List.drop_drop,pow_succ,mul_two]
    · simp only [pair,menu]
      refine ((List.merge_perm_append _).append_right _).trans ?_
      rw [List.append_assoc]
      exact (pr.append_left _).trans pl
    · simp only [pair,height,hl,hr,max_self]
    · simp only [pair,nodes,pow_succ]
      omega

theorem tree_spec (R : List (List I))
    (hs : ∀ s ∈ R, s.Pairwise (fun i j => v i ≤ v j)) :
    Valid v (tree v R) ∧ (menu v (tree v R)).Perm R.flatten ∧
    (menu v (tree v R)).Pairwise (fun i j => v i ≤ v j) ∧
    height (tree v R) ≤ Nat.log 2 R.length + 1 ∧
    nodes (tree v R) ≤ 4 * (R.length + 1) := by
  obtain ⟨hd,hv,hp,ho,hh,hn⟩ := fill_spec v (Nat.log 2 R.length + 1) R hs
  rw [hd,List.drop_eq_nil_of_le (Nat.lt_pow_succ_log_self (by decide : 1 < 2) R.length).le,
    List.flatten_nil,List.append_nil] at hp
  refine ⟨hv,hp,ho,hh.le,?_⟩
  have hb : 2 ^ Nat.log 2 R.length ≤ R.length + 1 := by
    by_cases hz : R.length = 0
    · simp [hz,Nat.log_zero_right]
    · exact (Nat.pow_log_le_self 2 hz).trans (Nat.le_succ _)
  unfold tree
  rw [pow_succ] at hn
  omega

end
end Lumii.Localize.Tournament
