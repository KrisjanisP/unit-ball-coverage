import Lumii.Localize.AddressTree
import Lumii.Localize.Directory
import Lumii.Localize.Visit

/-!
The addressed walk uses one directory per axis and reads the final label
directly from the tag. Stamping a visit preserves its output and budgets.
-/

open Lumii.SphereChart
namespace Lumii.Localize.Implicit.Addressed
noncomputable section
open scoped Classical

variable {n : ℕ} (p B : Fin n → Space)

def Walk (p : Fin n → Space) :
    Axes → List Table → List (Tag n) → List (List (Edge n)) → ℕ → ℕ → Prop
  | [], [], U, V, t, b =>
    (∀ u ∈ U, u.2 < n) ∧
    V = [U.map tip] ∧ U.length+1 ≤ t ∧ U.length+1 ≤ b
  | j :: J, D :: Ds, U, V, t, b =>
    -- Check the tails even when there are no windows to visit.
    if J.length = Ds.length then
      let c := start p j (fetch D) U
      ∃ (G : List (List (Tag n))) (k : ℕ)
        (F : List (Tag n) → List (List (Edge n))) (T S : List (Tag n) → ℕ),
        Emit (key p j) (fetch D) c [] G k ∧ V = G.flatMap F ∧
        (∀ X ∈ G, Walk p J Ds X (F X) (T X) (S X)) ∧
        U.length+1 + nodes c + k + G.length + (G.map List.length).sum +
          (G.map T).sum ≤ t ∧
        U.length+1 + 2 * nodes c + G.toFinset.sup List.length +
          G.toFinset.sup S ≤ b
    else False
  | _, _, _, _, _, _ => False

def tables (B : Fin n → Space) : Axes → Axes → List Table
  | _, [] => []
  | K, j :: J => table B K j :: tables B (j :: K) J

theorem tables_length (K J : Axes) : (tables B K J).length = J.length := by
  induction J generalizing K with
  | nil => rfl
  | cons j J ih => rw [tables,List.length_cons,ih,List.length_cons]

theorem walk_of_visit (hi : Function.Injective B) {K J : Axes}
    (hk : ∀ k, k ∈ K ∨ k ∈ J) {U : List (Record n)} {V : List (List (Edge n))} {t b : ℕ}
    (h : Visit p B K J U V t b) :
    Walk p J (tables B K J) (U.map (stamp B K)) V t b := by
  induction J generalizing K U V t b with
  | nil =>
    rw [Visit] at h
    obtain ⟨hu,hv,ht,hb⟩ := h
    rw [tables,Walk,List.length_map]
    refine ⟨?_,?_,ht,hb⟩
    · intro r hr
      obtain ⟨u,hm,rfl⟩ := List.mem_map.mp hr
      exact (stamp_address B K u ⟨_,hu u hm⟩).1
    · have hK : ∀ k, k ∈ K := by simpa using hk
      rw [hv,List.map_map]
      exact congrArg (fun L => [L]) (List.map_congr_left fun u hm =>
        (tip_decode B K hi hK u (hu u hm)).symm)
  | cons j J ih =>
    rw [Visit] at h
    obtain ⟨G,k,F,T,S,he,hv,hx,ht,hb⟩ := h
    have hK : ∀ k, k ∈ j :: K ∨ k ∈ J := by
      intro k
      simp only [List.mem_cons] at hk ⊢
      exact (hk k).elim (fun h => .inl (.inr h)) (Or.imp_left Or.inl)
    let mark := List.map (stamp B (j :: K))
    let unstamp : List (Tag n) → List (Record n) := List.map Prod.fst
    have back (X : List (Record n)) : unstamp (mark X) = X := by
      unfold unstamp mark
      rw [List.map_map]
      exact List.map_id X
    have len (X : List (Record n)) : (mark X).length = X.length := List.length_map _
    have hd : ∀ u, (stamp B (j :: K) u).1 = u := fun _ => rfl
    have hr := fetch_stamp B K j
    rw [tables,Walk,ite_eq_left (tables_length B (j :: K) J).symm,← tag_start hd hr]
    refine ⟨G.map mark,k,F ∘ unstamp,T ∘ unstamp,S ∘ unstamp,tag_emit hd hr he,?_,?_,?_,?_⟩
    · simpa only [List.flatMap_map,Function.comp_def,back] using hv
    · intro Y hY
      obtain ⟨X,hX,rfl⟩ := List.mem_map.mp hY
      simp only [Function.comp_apply,back]
      exact ih hK (hx X hX)
    · simpa only [List.length_map,tag_nodes,List.map_map,Function.comp_def,len,back] using ht
    · have hG : (G.map mark).toFinset = G.toFinset.image mark := by
        ext X
        simp
      simpa only [List.length_map,tag_nodes,hG,Finset.sup_image,Function.comp_def,len,back] using hb

def initial (n : ℕ) : List (Tag n) := (List.finRange n).map (fun i => ((i,[]),0))

theorem initial_eq : initial n = (startList n).map (stamp B []) := by
  have hz : (prefixes B []).idxOf [] = 0 := by
    unfold prefixes
    cases List.finRange n with
    | nil => rfl
    | cons i l => exact List.idxOf_cons_self
  simp only [initial,startList,List.map_map,Function.comp_def,stamp,hz]

theorem walk_online (hi : Function.Injective B)
    (hg : ∀ i k j, B i j < B k j → B i j + 1 < B k j) :
    Walk p (List.finRange 3) (tables B [] (List.finRange 3)) (initial n) (online p B)
      (events p B [] (List.finRange 3) (startList n))
      (live p B [] (List.finRange 3) (startList n)) := by
  rw [initial_eq B]
  exact walk_of_visit p B hi (fun k => .inr (List.mem_finRange k)) (visit_online p B hg)

end
end Lumii.Localize.Implicit.Addressed
