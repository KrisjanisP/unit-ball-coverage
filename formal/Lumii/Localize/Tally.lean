import Lumii.Localize.Online

/-!
Structural costs of a depth-first traversal. We count records, tree
nodes, a path allowance per pop, and one extra probe per window. At
the leaves we count packing, with the placements charged separately.
Space adds the suspended frames, including a second copy of the tree
for updates and one window in each deque. Supremum and sum are measures
on the trace, not data structures built by the traversal.
-/

open Lumii.SphereChart Lumii.Localize.Tournament
namespace Lumii.Localize.Implicit
noncomputable section
open scoped Classical

variable {n : ℕ} (p B : Fin n → Space)

def events (p B : Fin n → Space) : Axes → Axes → List (Record n) → ℕ
  | _, [], U => U.length + 1
  | K, j :: J, U =>
    let t := setup p B K j U
    let M := sequence p B K j U
    let G := groups p B K j U
    U.length + 1 + nodes t + (height t + 2) * M.length +
      G.length + (G.map List.length).sum + (G.map (events p B (j :: K) J)).sum

def live (p B : Fin n → Space) : Axes → Axes → List (Record n) → ℕ
  | _, [], U => U.length + 1
  | K, j :: J, U =>
    let G := (groups p B K j U).toFinset
    U.length + 1 + 2 * nodes (setup p B K j U) + G.sup List.length +
      G.sup (live p B (j :: K) J)

private theorem width_here (K J : Axes) (U : List (Record n)) (hu : U.Nodup) {w : ℕ}
    (hw : width p B K J U.toFinset ≤ w) : U.length ≤ w := by
  rw [← List.toFinset_card_of_nodup hu]
  cases J with
  | nil => exact hw
  | cons j J => rw [width] at hw; exact (le_max_left _ _).trans hw

private theorem width_next (K J : Axes) (j : Fin 3) (U : List (Record n))
    (hr : (groups p B K j U).map List.toFinset = roll p B K j U.toFinset) {w : ℕ}
    (hw : width p B K (j :: J) U.toFinset ≤ w)
    {X} (hx : X ∈ groups p B K j U) :
    width p B (j :: K) J X.toFinset ≤ w := by
  rw [width,← hr] at hw
  refine (Finset.le_sup ?_).trans ((le_max_right _ _).trans hw)
  exact List.mem_toFinset.mpr (List.mem_map_of_mem hx)

theorem live_bound (hg : ∀ i k j, B i j < B k j → B i j + 1 < B k j)
    (K J : Axes) (U : List (Record n)) (hu : U.Nodup) {w : ℕ}
    (hw : width p B K J U.toFinset ≤ w) :
    live p B K J U ≤ 16 * (J.length + 1) * (w + 1) := by
  induction J generalizing K U with
  | nil =>
    have h := width_here p B K [] U hu hw
    rw [live,List.length_nil]
    omega
  | cons j J ih =>
    obtain ⟨_,_,hn,_,_,_,hr,_,hx⟩ := stage p B hg K j U hu
    have h := width_here p B _ _ U hu hw
    have hq : (groups p B K j U).toFinset.sup List.length ≤ 6 * U.length :=
      Finset.sup_le fun X hX => (hx X (List.mem_toFinset.mp hX)).2.2
    have hc : (groups p B K j U).toFinset.sup (live p B (j :: K) J) ≤
        16 * (J.length + 1) * (w + 1) := by
      refine Finset.sup_le fun X hX => ?_
      have hX' := List.mem_toFinset.mp hX
      exact ih _ X (hx X hX').1 (width_next p B _ _ _ _ hr hw hX')
    rw [live, List.length_cons, Nat.mul_succ 16 (J.length+1), Nat.add_mul]
    omega

theorem events_bound (hg : ∀ i k j, B i j < B k j → B i j + 1 < B k j)
    (K J : Axes) (U : List (Record n)) (hu : U.Nodup) {w : ℕ}
    (hw : width p B K J U.toFinset ≤ w) :
    events p B K J U ≤ 6 * (U.length + 1) +
      (Nat.log 2 w + 32) * loads p B K J U.toFinset := by
  induction J generalizing K U with
  | nil => rw [events, loads]; omega
  | cons j J ih =>
    obtain ⟨_,hh,hn,_,hl,_,hr,hs,hx⟩ := stage p B hg K j U hu
    let G := groups p B K j U
    let M := sequence p B K j U
    let T := setup p B K j U
    let a := Nat.log 2 w + 32
    let f := loads p B (j :: K) J
    have hlen : G.length ≤ (G.map List.length).sum := by
      have h := List.length_le_sum_of_one_le (G.map List.length) (by
        intro i hi
        obtain ⟨X,hX,rfl⟩ := List.mem_map.mp hi
        exact (hx X hX).2.1)
      rwa [List.length_map] at h
    have hc : (G.map (events p B (j :: K) J)).sum ≤
        (G.map (fun X => 12 * X.length + a * f X.toFinset)).sum := by
      refine List.sum_le_sum fun X hX => ?_
      refine (ih _ X (hx X hX).1 (width_next p B _ _ _ _ hr hw hX)).trans ?_
      have hpos := (hx X hX).2.1
      exact Nat.add_le_add_right (by omega) _
    rw [List.sum_map_add,List.sum_map_mul_left,List.sum_map_mul_left] at hc
    have hlog := Nat.log_mono_right (b := 2) (width_here p B _ _ U hu hw)
    have hpop : (height T + 2) * M.length ≤ (Nat.log 2 w + 3) * M.length :=
      Nat.mul_le_mul_right _ (by unfold T; omega)
    rw [events, loads, ← hr, ← hl, List.map_map, Nat.mul_add (Nat.log 2 w + 32)]
    change U.length + 1 + nodes T + (height T + 2) * M.length +
      G.length + (G.map List.length).sum + (G.map (events p B (j :: K) J)).sum ≤
        6 * (U.length + 1) + (a * M.length + a * (G.map (fun X => f X.toFinset)).sum)
    have hrem : a * M.length = (Nat.log 2 w + 3) * M.length + 29 * M.length := by
      unfold a
      ring
    change (G.map List.length).sum ≤ 2 * M.length at hs
    change nodes T ≤ 4 * (U.length+1) at hn
    omega

def overhead (n : ℕ) := (n + 1)^2 * (Nat.log 2 (n+2) + 1)

theorem traversal_cost (hg : ∀ i k j, B i j < B k j → B i j + 1 < B k j) :
    events p B [] (List.finRange 3) (startList n) ≤ 286 * overhead n ∧
    live p B [] (List.finRange 3) (startList n) ≤ 13824 * (n+1) := by
  obtain ⟨hn,hl,he⟩ := start_spec n
  obtain ⟨hd,hw,_⟩ := root_cost p B hg
  rw [← he] at hd hw
  refine ⟨(events_bound p B hg _ _ _ hn hw).trans ?_,
    (live_bound p B hg _ _ _ hn hw).trans ?_⟩
  · have hlog : Nat.log 2 (216*n) ≤ Nat.log 2 (n+2) + 8 := by
      by_cases hz : 216*n = 0
      · rw [hz,Nat.log_zero_right]; omega
      apply Nat.le_of_lt_succ
      apply Nat.log_lt_of_lt_pow hz
      rw [show (Nat.log 2 (n+2)+8).succ = (Nat.log 2 (n+2)).succ + 8 by omega,pow_add]
      have := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (n+2)
      norm_num
      omega
    have ha : n+1 ≤ (n+1)^2 := by nlinarith
    have hb : n^2 ≤ (n+1)^2 := Nat.pow_le_pow_left (by omega) _
    have hs : n+1 ≤ overhead n :=
      ha.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
    rw [hl]
    have hmul := Nat.mul_le_mul
      (show Nat.log 2 (216*n)+32 ≤ 40 * (Nat.log 2 (n+2)+1) by omega)
      (hd.trans (Nat.mul_le_mul_left 7 hb))
    refine (Nat.add_le_add (Nat.mul_le_mul_left 6 hs) hmul).trans_eq ?_
    unfold overhead
    ring
  · rw [List.length_finRange]
    omega

end
end Lumii.Localize.Implicit
