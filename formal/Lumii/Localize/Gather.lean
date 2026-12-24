import Lumii.Localize.Flow

open Lumii.SphereChart Lumii.Driver Lumii.Driver.Consensus
open Lumii.Driver.Addressed Lumii.Driver.Addressed.Primitive
open Flat.Exchange
namespace Lumii.Localize.Implicit.Addressed.Flow
noncomputable section
open scoped Classical

variable {n b : ℕ} {R : Flat.ROM} {p q : Fin n → Space} {j : Fin 3}
  {J : Axes} {D : Table} {Ds : List Table} {t u : Tree n}
  {Q r : List (Tag n)}

private theorem descend_path {c : ℝ} {rev : List (Tag n)}
    (he : peek (fetch D) t = none ∨ ∃ i, peek (fetch D) t = some i ∧ c + 4 < key p j i.1)
    (S : List (Frame n)) (a : Winner 3) (x : Store b) :
    let W := Q ++ rev.reverse
    Path R p q (.run (.gather j J D Ds c t Q rev :: S) a x)
      (.run (.enter J Ds W ::
        .loop j J D Ds t (W.dropWhile (fun z => decide (key p j z.1 ≤ c + 2))) :: S) a x)
      (W.length + 1) 0 0 (2 + 2 * nodes t + 2 * W.length + load S) (2 + S.length) := by
  intro W
  refine Path.single (.descend he) ?_ ?_ ?_ ?_
  · simp only [State.size, load_cons, Frame.size, W, List.length_append, List.length_reverse]
    omega
  · simp only [State.depth, List.length_cons]
    omega
  · have hd := List.length_dropWhile_le (fun z => decide (key p j z.1 ≤ c + 2)) W
    simp only [State.size, load_cons, Frame.size]
    omega
  · simp only [State.depth, List.length_cons]
    omega

/-- Taking a winner moves it from the remaining pull into the reversed prefix
without changing the final window or the number of tournament nodes. -/
private theorem gather_path {k : ℕ} {c : ℝ}
    (hf : Pull (key p j) (fetch D) (c + 4) t r u k)
    (rev : List (Tag n)) (S : List (Frame n)) (a : Winner 3) (x : Store b) :
    let W := Q ++ (rev.reverse ++ r)
    Path R p q (.run (.gather j J D Ds c t Q rev :: S) a x)
      (.run (.enter J Ds W ::
        .loop j J D Ds u (W.dropWhile (fun z => decide (key p j z.1 ≤ c + 2))) :: S) a x)
      (k + (W.length + 1)) 0 0 (2 + 2 * nodes t + 2 * W.length + load S) (2 + S.length) := by
  induction hf generalizing rev with
  | done he =>
    simp only [List.append_nil, Nat.zero_add]
    exact descend_path (.inl he) S a x
  | above he hi =>
    simp only [List.append_nil, Nat.zero_add]
    exact descend_path (.inr ⟨_, he, hi⟩) S a x
  | @step t i L u k he hi _ ih =>
    have tail := ih (i :: rev)
    simp only [List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append,
      nodes_pop] at tail
    dsimp only
    rw [Nat.add_assoc (visits _ _ t) k]
    refine Path.cons ?_ ?_ (.take he hi) tail
    · simp only [State.size, load_cons, Frame.size, List.length_append, List.length_reverse,
        List.length_cons]
      omega
    · simp only [State.depth, List.length_cons]
      omega

theorem window_path {i : Tag n} {k : ℕ}
    (ha : Q.head?.or (peek (fetch D) t) = some i)
    (hf : Pull (key p j) (fetch D) (key p j i.1 + 4) t r u k)
    (S : List (Frame n)) (a : Winner 3) (x : Store b) :
    Path R p q (.run (.loop j J D Ds t Q :: S) a x)
      (.run (.enter J Ds (Q ++ r) :: .loop j J D Ds u ((Q ++ r).dropWhile
        (fun z => decide (key p j z.1 ≤ key p j i.1 + 2))) :: S) a x)
      (1 + k + ((Q ++ r).length + 1)) 0 0
      (2 + 2 * nodes t + 2 * (Q ++ r).length + load S) (2 + S.length) := by
  rw [Nat.add_assoc 1 k]
  refine Path.cons ?_ ?_ (.beginWindow ha) (gather_path hf [] S a x)
  · simp only [State.size, load_cons, Frame.size, List.length_append]
    omega
  · simp only [State.depth, List.length_cons]
    omega

end
end Lumii.Localize.Implicit.Addressed.Flow
