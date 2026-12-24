import Lumii.Localize.Gather

open Lumii.SphereChart Lumii.Driver Lumii.Driver.Consensus
open Lumii.Driver.Addressed Lumii.Driver.Addressed.Primitive
open Flat.Exchange
namespace Lumii.Localize.Implicit.Addressed.Flow
noncomputable section
open scoped Classical

variable {n b : ℕ} {R : Flat.ROM} {p q : Fin n → Space}
  {J : Axes} {Ds : List Table} {U : List (Tag n)} {V : List (List (Edge n))}
  {k s : ℕ}

/-- A frame consumes a prefix of calls. Its continuation starts with the
accumulator and store reached at the end of that prefix. -/
private def Consumes (b : ℕ) (R : Flat.ROM) (p q : Fin n → Space) (f : Frame n)
    (V : List (List (Edge n))) (k s l : ℕ) : Prop :=
  ∀ (S : List (Frame n)) {rest a} {x y : Store b} {t d},
    Chain R p q (V ++ rest) a x y t d →
    ∃ a' x' e j r t' d',
      Path R p q (.run (f :: S) a x) (.run S a' x') e j r (s + load S) (l + S.length) ∧
      e ≤ k ∧ j + t' = t ∧ r + d' = d ∧ Chain R p q rest a' x' y t' d'

private theorem emit_consumes {j : Fin 3} {D : Table} {t : Tree n} {Q : List (Tag n)}
    {G : List (List (Tag n))} {F : List (Tag n) → List (List (Edge n))}
    {T B : List (Tag n) → ℕ} {M H : ℕ}
    (he : Emit (key p j) (fetch D) t Q G k)
    (children : ∀ X ∈ G, X.length ≤ M ∧ B X ≤ H ∧
      Consumes b R p q (.enter J Ds X) (F X) (2 * T X) (2 * B X) (J.length + 1)) :
    Consumes b R p q (.loop j J D Ds t Q) (G.flatMap F)
      (1 + 2 * (k + G.length + (G.map List.length).sum + (G.map T).sum))
      (2 + 2 * nodes t + 2 * M + 2 * H) (J.length + 2) := by
  induction he with
  | done hp =>
    intro S rest a x y t d h
    refine ⟨a, x, 1, 0, 0, t, d, Path.single (.done hp) ?_ ?_ ?_ ?_, ?_,
      Nat.zero_add _, Nat.zero_add _, h⟩
    · simp only [State.size, load_cons, Frame.size, List.length_nil]
      omega
    · simp only [State.depth, List.length_cons]
      omega
    · simp only [State.size]
      omega
    · simp only [State.depth]
      omega
    · omega
  | @step t Q i r u k G l ha hf _ ih =>
    intro S rest a x y ticks traffic h
    obtain ⟨hm, hb, child⟩ := children (Q ++ r) List.mem_cons_self
    have tail := ih (fun X hX => children X (List.mem_cons_of_mem _ hX))
    have hn := nodes_pull hf
    have hd := List.length_dropWhile_le
      (fun z => decide (key p j z.1 ≤ key p j i.1 + 2)) (Q ++ r)
    rw [List.flatMap_cons, List.append_assoc] at h
    obtain ⟨a₁, x₁, e₁, j₁, d₁, t₁, r₁, pc, ec, tc, dc, hc⟩ :=
      child (.loop j J D Ds u ((Q ++ r).dropWhile
        (fun z => decide (key p j z.1 ≤ key p j i.1 + 2))) :: S) h
    obtain ⟨a₂, x₂, e₂, j₂, d₂, t₂, r₂, pt, et, tt, dt, ht⟩ := tail S hc
    refine ⟨a₂, x₂, _, _, _, t₂, r₂,
      ((window_path ha hf S a x).mono ?_ ?_).join ((pc.mono ?_ ?_).join (pt.mono ?_ ?_)),
      ?_, ?_, ?_, ht⟩
    · omega
    · omega
    · simp only [load_cons, Frame.size]
      omega
    · rw [List.length_cons]
      omega
    · omega
    · exact le_rfl
    · simp only [List.length_cons, List.map_cons, List.sum_cons]
      omega
    · omega
    · omega

private theorem walk_consumes (w : Walk p J Ds U V k s) :
    Consumes b R p q (.enter J Ds U) V (2 * k) (2 * s) (J.length + 1) := by
  induction J generalizing Ds U V k s with
  | nil =>
    cases Ds with
    | cons => rw [Walk.eq_def] at w; contradiction
    | nil =>
      rw [Walk] at w
      obtain ⟨hu, rfl, hk, hs⟩ := w
      intro S rest a x y t d h
      rw [List.cons_append, List.nil_append] at h
      cases h with
      | cons run tail =>
        refine ⟨_, _, _, _, _, _, _, Path.single (.leaf hu run) ?_ ?_ ?_ ?_, ?_,
          rfl, rfl, tail⟩
        · simp only [State.size, load_cons, Frame.size]
          omega
        · simp only [State.depth, List.length_cons, List.length_nil]
          omega
        · simp only [State.size]
          omega
        · simp only [State.depth]
          omega
        · omega
  | cons j J ih =>
    cases Ds with
    | nil => rw [Walk.eq_def] at w; contradiction
    | cons D Ds =>
      rw [Walk] at w
      split at w
      · obtain ⟨G, l, F, T, B, he, rfl, hw, hk, hs⟩ := w
        have loop := emit_consumes (b := b) (R := R) (q := q) (J := J) (Ds := Ds)
          (F := F) (T := T) (B := B) (M := G.toFinset.sup List.length)
          (H := G.toFinset.sup B) he (fun X hX =>
            ⟨Finset.le_sup (f := List.length) (List.mem_toFinset.mpr hX),
             Finset.le_sup (f := B) (List.mem_toFinset.mpr hX), ih (hw X hX)⟩)
        intro S rest a x y t d h
        obtain ⟨a', x', e, j', r, t', d', path, hk', ht, hd, tail⟩ := loop S h
        refine ⟨a', x', _, _, _, t', d', Path.cons ?_ ?_ .enter (path.mono ?_ ?_),
          ?_, ?_, ?_, tail⟩
        · simp only [State.size, load_cons, Frame.size]
          omega
        · simp only [State.depth, List.length_cons]
          omega
        · omega
        · rw [List.length_cons]
        · omega
        · omega
        · omega
      · contradiction

/-- Execute the walk, then report once, preserving the chain's exact primitive
ticks, external traffic and final store. -/
theorem walk_path {t d : ℕ} {a : Winner 3} {x y : Store b}
    (w : Walk p J Ds U V k s) (h : Chain R p q V a x y t d) :
    ∃ e, Path R p q (.run [.enter J Ds U] a x) (.halt y) e t d (2 * s) (J.length + 1) ∧
      e ≤ 2 * k + 1 := by
  obtain ⟨a', x', e, j, r, t', d', path, he, ht, hd, tail⟩ :=
    walk_consumes w [] (rest := []) (by simpa only [List.append_nil] using h :
      Chain R p q (V ++ []) a x y t d)
  cases tail with
  | done run =>
    rw [← ht, ← hd]
    refine ⟨e + 1, path.join (Path.single (.report run) ?_ ?_ ?_ ?_), Nat.add_le_add_right he 1⟩
    all_goals simp only [State.size, State.depth, load, List.length_nil, Nat.zero_le]

end
end Lumii.Localize.Implicit.Addressed.Flow
