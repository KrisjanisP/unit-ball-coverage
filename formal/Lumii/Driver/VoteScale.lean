import Lumii.Driver.Consensus

/-! A scan chooses one rational scale for the two point clouds. The
maximum includes zero, so the scale is positive even on an empty tape. -/

open Lumii.SphereChart

namespace Lumii.Driver.Consensus
noncomputable section

def voteSize (v : Space) : ℝ := max |v 0| (max |v 1| |v 2|)

def magnitude {n : ℕ} (v : Fin n → Space) := above (fun i => voteSize (v i))

def spacing {n : ℕ} (v : Fin n → Space) : ℝ := 256 * magnitude v * ((n : ℝ) + 1)^6

theorem magnitude_pos {n : ℕ} (v : Fin n → Space) : 0 < magnitude v := by
  unfold magnitude above
  exact add_pos_of_pos_of_nonneg one_pos (Finset.le_max' _ _ (by simp))

theorem vote_bound {n : ℕ} (v : Fin n → Space) (i : Fin n) (j : Fin 3) :
    |v i j| ≤ magnitude v := by
  refine le_trans (b := voteSize (v i)) ?_ ?_
  · fin_cases j
    · exact le_max_left _ _
    · exact (le_max_left _ _).trans (le_max_right _ _)
    · exact (le_max_right _ _).trans (le_max_right _ _)
  · unfold magnitude above
    exact le_trans (Finset.le_max' _ _ (by simp)) (le_add_of_nonneg_left zero_le_one)

theorem spacing_rat {n : ℕ} (v : Fin n → Space)
    (hr : ∀ i j, ∃ t : ℚ, v i j = (t : ℝ)) : ∃ t : ℚ, spacing v = (t : ℝ) := by
  have ha (i : Fin n) (j : Fin 3) : ∃ t : ℚ, |v i j| = (t : ℝ) := by
    obtain ⟨t, ht⟩ := hr i j
    exact ⟨|t|, by rw [ht, Rat.cast_abs]⟩
  have hs (i : Fin n) : ∃ t : ℚ, voteSize (v i) = (t : ℝ) := by
    unfold voteSize
    rcases max_choice |v i 0| (max |v i 1| |v i 2|) with h | h <;> rw [h]
    · exact ha i 0
    rcases max_choice |v i 1| |v i 2| with h' | h' <;> rw [h']
    · exact ha i 1
    · exact ha i 2
  let S := insert 0 (Finset.univ.image (fun i => voteSize (v i)))
  have hm : ∃ t : ℚ, S.max' (by simp [S]) = (t : ℝ) := by
    have h := Finset.max'_mem S (by simp [S])
    rcases Finset.mem_insert.mp h with h | h
    · exact ⟨0, by rw [Rat.cast_zero]; exact h⟩
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h
    exact hi ▸ hs i
  obtain ⟨t, ht⟩ := hm
  refine ⟨256 * (1 + t) * ((n : ℚ) + 1)^6, ?_⟩
  have he : magnitude v = 1 + (t : ℝ) := congrArg (1 + ·) ht
  rw [spacing, he]
  push_cast
  rfl

theorem spacing_flow {X : Type} {n : X → ℕ} (v : (x : X) → Fin (n x) → Space) :
    Flow 1 n (layout (blank X) (tape (order n) v))
      (layout (fun x => spacing (v x)) (tape (order n) v)) := by
  have first : Computes 1 (blank X) (tape (order n) v) (fun x => magnitude (v x)) := by
    refine upper (order n) (order_all n) (fun x i => voteSize (v x i)) ?_
    have i := Circuit.refl (fun t : Σ x, Fin (n x) => (blank X t.1, v t.1 t.2))
    exact (i.snd.coord 0).abs.max ((i.snd.coord 1).abs.max (i.snd.coord 2).abs)
  let u := fun x => ((n x : ℝ), magnitude (v x))
  have i := Circuit.refl u
  have inc := i.fst.add (Circuit.one u)
  have c : Circuit u (fun _ => (256 : ℝ)) :=
    (Circuit.two u).sq.sq.sq.congr fun _ => by norm_num
  have p : Circuit u (fun x => ((n x : ℝ) + 1)^6) :=
    (inc.sq.mul inc).sq.congr fun _ => by dsimp [u]; ring
  have out : Circuit u (fun x => spacing (v x)) := (c.mul i.snd).mul p
  have last := header (i.fst.pair out) (tape (order n) v) 1
  refine Flow.seq (Flow.congr first (by simp [len, order]) (fun _ _ => rfl)
    (fun _ _ => rfl)) (last.congr (by simp [len, order]) ?_ ?_)
  · intro x s
    simp [layout, frame, order, u]
  · intro x s
    simp [layout, frame, order, u]

end
end Lumii.Driver.Consensus
