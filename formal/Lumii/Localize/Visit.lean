import Lumii.Localize.Interleave
import Lumii.Localize.Tally

/-!
Structural execution certificate. The output lists and functions that
index recursive certificates are mathematical traces. Each window is
visited separately while the parent keeps only its own active records,
tournament and deque. All child visits are charged, including repeated
windows. Only the largest child workspace is live at one time.
-/

open Lumii.SphereChart
namespace Lumii.Localize.Implicit
noncomputable section
open scoped Classical

variable {n : ℕ} (p B : Fin n → Space)

def Visit (p B : Fin n → Space) :
    Axes → Axes → List (Record n) → List (List (Edge n)) → ℕ → ℕ → Prop
  | K, [], U, V, t, b =>
    (∀ u ∈ U, stem B K (decode B K u) = u) ∧
    V = [U.map (decode B K)] ∧ U.length+1 ≤ t ∧ U.length+1 ≤ b
  | K, j :: J, U, V, t, b =>
    let c := Cursor.start p B K j U
    ∃ (G : List (List (Record n))) (k : ℕ)
      (F : List (Record n) → List (List (Edge n))) (T S : List (Record n) → ℕ),
      Cursor.Emit (key p j) B K j c [] G k ∧ V = G.flatMap F ∧
      (∀ X ∈ G, Visit p B (j :: K) J X (F X) (T X) (S X)) ∧
      U.length+1 + Cursor.nodes c + k + G.length + (G.map List.length).sum +
        (G.map T).sum ≤ t ∧
      U.length+1 + 2 * Cursor.nodes c + G.toFinset.sup List.length +
        G.toFinset.sup S ≤ b

theorem visit_route (hg : ∀ i k j, B i j < B k j → B i j + 1 < B k j)
    (K J : Axes) (U : List (Record n)) (hu : U.Nodup)
    (ha : ∀ u ∈ U, ∃ e, stem B K e = u) :
    Visit p B K J U (route p B K J U) (events p B K J U) (live p B K J U) := by
  induction J generalizing K U with
  | nil =>
    rw [Visit,route,events,live]
    refine ⟨fun u h => ?_,rfl,le_refl _,le_refl _⟩
    rw [decode,dite_eq_left (ha u h)]
    exact (ha u h).choose_spec
  | cons j J ih =>
    obtain ⟨_,_,_,_,_,_,hr,_,hx⟩ := stage p B hg K j U hu
    obtain ⟨k,hk,hb⟩ := Cursor.emit_groups p B hg K j U hu
    have hn : Cursor.nodes (Cursor.start p B K j U) = Tournament.nodes (setup p B K j U) :=
      (Cursor.nodes_expand B K j _).symm.trans (congrArg _ (Cursor.expand_start p B K j U))
    rw [Visit,route,events,live]
    refine ⟨_,k,route p B (j :: K) J,events p B (j :: K) J,live p B (j :: K) J,
      hk,rfl,?_,?_,?_⟩
    · intro X hX
      refine ih _ X (hx X hX).1 (fun u hu => ?_)
      have hset : X.toFinset ∈ roll p B K j U.toFinset := by
        rw [← hr]
        exact List.mem_map_of_mem hX
      obtain ⟨Y,hy,he⟩ := List.mem_map.mp hset
      have hmem : u ∈ Y.toFinset := he.symm ▸ List.mem_toFinset.mpr hu
      have hv := Finset.mem_toList.mp (strips_subset _ _ hy (List.mem_toFinset.mp hmem))
      obtain ⟨_,_,hc⟩ := Finset.mem_biUnion.mp hv
      exact ((mem_children ..).mp hc).2
    · rw [hn]
      have h : k ≤ (Tournament.height (setup p B K j U) + 2) *
          (sequence p B K j U).length :=
        hb.trans (Nat.mul_le_mul_right _ (Nat.le_succ _))
      omega
    · rw [hn]

theorem visit_online (hg : ∀ i k j, B i j < B k j → B i j + 1 < B k j) :
    Visit p B [] (List.finRange 3) (startList n) (online p B)
      (events p B [] (List.finRange 3) (startList n))
      (live p B [] (List.finRange 3) (startList n)) := by
  refine visit_route p B hg _ _ _ (start_spec n).1 ?_
  intro u hu
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hu
  exact ⟨(i,i),rfl⟩

end
end Lumii.Localize.Implicit
