import Lumii.Localize.Balanced
import Lumii.Localize.Sharing
import Lumii.Localize.Stream
import Lumii.Localize.StreamCost

/-!
Use the actual cursor order for the tournament and the leaves. Lists of
events describe the order of a depth-first traversal. `stage` certifies
that a single pass through the tournament suffices to feed the deque.
-/

open Lumii.SphereChart Lumii.Localize.Tournament
namespace Lumii.Localize.Implicit
noncomputable section
open scoped Classical

variable {n : ℕ} (p B : Fin n → Space)

def setup (p B : Fin n → Space) (K : Axes) (j : Fin 3) (U : List (Record n)) :=
  tree (key p j) (runs B K j U)

def sequence (p B : Fin n → Space) (K : Axes) (j : Fin 3) (U : List (Record n)) :=
  menu (key p j) (setup p B K j U)

def groups (p B : Fin n → Space) (K : Axes) (j : Fin 3) (U : List (Record n)) :=
  emitted p j (sequence p B K j U)

theorem stage (hg : ∀ i k j, B i j < B k j → B i j + 1 < B k j)
    (K : Axes) (j : Fin 3) (U : List (Record n)) (hu : U.Nodup) :
    let t := setup p B K j U
    let M := sequence p B K j U
    let G := groups p B K j U
    Valid (key p j) t ∧ height t ≤ Nat.log 2 U.length + 1 ∧ nodes t ≤ 4 * (U.length+1) ∧
    M.Nodup ∧ M.length = (next B K j U.toFinset).card ∧
    (∃ k, Reads (key p j) t ((queueScan (key p j) [] M).flatMap Prod.fst) k ∧
      k ≤ (height t + 1) * M.length) ∧
    G.map List.toFinset = roll p B K j U.toFinset ∧
    (G.map List.length).sum ≤ 2 * M.length ∧
    ∀ X ∈ G, X.Nodup ∧ 0 < X.length ∧ X.length ≤ 6 * U.length := by
  intro t M G
  have ho : ∀ s ∈ runs B K j U, s.Pairwise (fun a b => key p j a ≤ key p j b) := by
    intro s hs
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hs
    exact cursor_sorted p B K j u
  obtain ⟨hv,hm,hs,hh,hn⟩ := tree_spec (key p j) _ ho
  rw [show (runs B K j U).length = U.length by simp [runs]] at hh hn
  obtain ⟨hd,hl,hq,hr,hw,hg'⟩ := merged_windows p B K j hg U M hu hs hm
  refine ⟨hv,hh,hn,hd,hl,?_,hr,hw,hg'⟩
  rw [hq]
  exact drains _ t hv

def route (p B : Fin n → Space) : Axes → Axes → List (Record n) → List (List (Edge n))
  | K, [], U => [U.map (decode B K)]
  | K, j :: J, U => (groups p B K j U).flatMap (route p B (j :: K) J)

theorem route_perm (hg : ∀ i k j, B i j < B k j → B i j + 1 < B k j)
    (K J : Axes) (U : List (Record n)) (hu : U.Nodup) :
    List.Forall₂ List.Perm (route p B K J U) (scan p B K J U.toFinset) := by
  induction J generalizing K U with
  | nil =>
    have hp : U.Perm U.toFinset.toList :=
      (List.perm_ext_iff_of_nodup hu (Finset.nodup_toList _)).mpr (by simp)
    rw [route,scan]
    exact .cons (hp.map _) .nil
  | cons j J ih =>
    obtain ⟨_,_,_,_,_,_,hr,_,hx⟩ := stage p B hg K j U hu
    rw [route,scan,← hr,List.flatMap_map]
    exact flat_perm _ _ _ (fun X h => ih _ X (hx X h).1)

def startList (n : ℕ) : List (Record n) := (List.finRange n).map (fun i => (i,[]))

theorem start_spec (n : ℕ) :
    (startList n).Nodup ∧ (startList n).length = n ∧ (startList n).toFinset = roots n := by
  refine ⟨List.Nodup.map (fun _ _ h => congrArg Prod.fst h) (List.nodup_finRange n),
    by simp [startList],?_⟩
  ext
  simp [startList,roots]

def online (p B : Fin n → Space) := route p B [] (List.finRange 3) (startList n)

theorem online_perm (hg : ∀ i k j, B i j < B k j → B i j + 1 < B k j) :
    List.Forall₂ List.Perm (online p B) (batches p B) := by
  obtain ⟨hn,_,he⟩ := start_spec n
  rw [batches,← he]
  exact route_perm p B hg _ _ _ hn

theorem route_width (hg : ∀ i k j, B i j < B k j → B i j + 1 < B k j)
    (K J : Axes) (U : List (Record n)) (hu : U.Nodup)
    {L : List (Edge n)} (hl : L ∈ route p B K J U) :
    L.length ≤ width p B K J U.toFinset := by
  induction J generalizing K U with
  | nil =>
    rw [route,List.mem_singleton] at hl
    rw [hl,List.length_map,width,List.toFinset_card_of_nodup hu]
  | cons j J ih =>
    obtain ⟨_,_,_,_,_,_,hr,_,hx⟩ := stage p B hg K j U hu
    rw [route,List.mem_flatMap] at hl
    obtain ⟨X,hX,hL⟩ := hl
    rw [width]
    refine le_max_of_le_right ((ih _ X (hx X hX).1 hL).trans (Finset.le_sup ?_))
    rw [← hr,List.mem_toFinset]
    exact List.mem_map_of_mem hX

theorem root_cost (hg : ∀ i k j, B i j < B k j → B i j + 1 < B k j) :
    loads p B [] (List.finRange 3) (roots n) ≤ 7 * n^2 ∧
    width p B [] (List.finRange 3) (roots n) ≤ 216 * n ∧
    ∀ L ∈ online p B, L.length ≤ 216 * n := by
  have hw := width_bound p B hg [] (List.finRange 3) (roots n)
  rw [List.length_finRange,roots_card] at hw
  refine ⟨?_,hw,?_⟩
  · let L : List (Edge n) := Finset.univ.toList
    have ha (e) : e ∈ L := by simp [L]
    rw [roots_active B L ha]
    have hh := loads_bound p B [] (List.finRange 3) L (fun _ _ f _ => ha f)
    rw [List.length_finRange, show L.length = n^2 by simp [L,Edge,sq]] at hh
    exact hh
  · intro L hl
    obtain ⟨hn,_,he⟩ := start_spec n
    rw [← he] at hw
    exact (route_width p B hg [] (List.finRange 3) _ hn hl).trans hw

end
end Lumii.Localize.Implicit
