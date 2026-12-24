import Lumii.Localize.Online

/-! Interleave tournament pops and deque windows. Only the specification
uses `menu`; the trace charges path visits for pops, not peeks. -/

namespace Lumii.Localize
noncomputable section
open scoped Classical

namespace Tournament
variable {I : Type} (v : I → ℝ)

inductive Fill (v : I → ℝ) (bound : ℝ) : Tree I → List I → Tree I → ℕ → Prop where
  | done {t} (he : peek t = none) : Fill v bound t [] t 0
  | above {t i} (he : peek t = some i) (hi : bound < v i) : Fill v bound t [] t 0
  | step {t i L u k} (he : peek t = some i) (hi : v i ≤ bound)
      (hs : Fill v bound (erase v t) L u k) :
      Fill v bound t (i :: L) u (visits v t + k)

theorem fill_spec (bound : ℝ) (t : Tree I) (h : Valid v t) :
    let read := (menu v t).takeWhile (fun x => decide (v x ≤ bound))
    ∃ u k, Fill v bound t read u k ∧ Valid v u ∧
      menu v u = (menu v t).dropWhile (fun x => decide (v x ≤ bound)) ∧
      height u = height t ∧ k ≤ (height t + 1) * read.length := by
  generalize he : menu v t = L
  induction L generalizing t with
  | nil =>
    exact ⟨t,0,.done ((peek_valid v h).trans (by rw [he]; rfl)),h,he,rfl,Nat.zero_le _⟩
  | cons i L ih =>
    have hp : peek t = some i := (peek_valid v h).trans (by rw [he]; rfl)
    by_cases hi : v i ≤ bound
    · obtain ⟨hv,hm,hd,_,hc⟩ := pop v t h
      rw [he,List.tail_cons] at hm
      obtain ⟨u,k,hf,hu,hl,hh,hk⟩ := ih _ hv hm
      rw [hd] at hh hk
      simp only [List.takeWhile_cons,List.dropWhile_cons,decide_eq_true hi,ite_true]
      refine ⟨u,_,.step hp hi hf,hu,hl,hh,?_⟩
      rw [List.length_cons,Nat.mul_succ]
      omega
    · simp only [List.takeWhile_cons,List.dropWhile_cons,decide_eq_true_eq,hi,ite_false]
      exact ⟨t,0,.above hp (lt_of_not_ge hi),h,he,rfl,Nat.zero_le _⟩

inductive Consume (v : I → ℝ) : Tree I → List I → List (List I) → ℕ → Prop where
  | done {t} (he : peek t = none) : Consume v t [] [] 0
  | step {t Q i read u k G l} (ha : Q.head?.or (peek t) = some i)
      (hf : Fill v (v i + 4) t read u k)
      (hs : Consume v u ((Q ++ read).dropWhile (fun x => decide (v x ≤ v i + 2))) G l) :
      Consume v t Q ((Q ++ read) :: G) (k + l)

theorem consume_scan (t : Tree I) (Q : List I) (h : Valid v t) :
    ∃ k, Consume v t Q ((queueScan v Q (menu v t)).map Prod.snd) k ∧
      k ≤ (height t + 1) * (menu v t).length := by
  induction d : (Q ++ menu v t).length using Nat.strong_induction_on generalizing t Q with
  | ind n ih =>
    rw [queueScan.eq_def]
    cases he : Q ++ menu v t with
    | nil =>
      obtain ⟨rfl,hm⟩ := List.append_eq_nil_iff.mp he
      exact ⟨0,.done ((peek_valid v h).trans (by rw [hm]; rfl)),Nat.zero_le _⟩
    | cons i L =>
      have ha : Q.head?.or (peek t) = some i := by
        rw [peek_valid v h,← List.head?_append,he]; rfl
      let read := (menu v t).takeWhile (fun x => decide (v x ≤ v i + 4))
      let kept := (Q ++ read).dropWhile (fun x => decide (v x ≤ v i + 2))
      obtain ⟨u,k,hf,hu,hm,hh,hk⟩ := fill_spec v (v i + 4) t h
      have hs : (kept ++ menu v u).length < n := by
        rw [hm,← d]
        exact queue_shrinks v Q _ he
      obtain ⟨l,hl,hb⟩ := ih _ hs u kept hu rfl
      rw [hm] at hl
      rw [hm,hh] at hb
      refine ⟨_,.step ha hf hl,?_⟩
      have hc := Nat.add_le_add hk hb
      rw [← Nat.mul_add,← List.length_append,List.takeWhile_append_dropWhile] at hc
      exact hc

end Tournament

open Lumii.SphereChart Tournament
namespace Implicit

theorem stage_consume {n : ℕ} (p B : Fin n → Space)
    (hg : ∀ i k j, B i j < B k j → B i j + 1 < B k j)
    (K : Axes) (j : Fin 3) (U : List (Record n)) (hu : U.Nodup) :
    ∃ k, Consume (key p j) (setup p B K j U) [] (groups p B K j U) k ∧
      k ≤ (Nat.log 2 U.length + 2) * (next B K j U.toFinset).card := by
  obtain ⟨hv,hh,_,_,hm,_⟩ := stage p B hg K j U hu
  obtain ⟨k,hk,hb⟩ := consume_scan (key p j) _ [] hv
  rw [← hm]
  exact ⟨k,hk,hb.trans (Nat.mul_le_mul_right _ (Nat.succ_le_succ hh))⟩

end Implicit
end
end Lumii.Localize
