import Lumii.Driver.Pipeline

/-! A fixed reduction with just one length word saved during the call.
The solver returns only a count. The decoder subtracts the source
length and compares the difference with the degeneracy threshold. -/

open Lumii.Reduction Lumii.PlaneCut.Ram Lumii.PlaneCut.Ram.Scan Lumii.PlaneCut.Ram.Rewrite

namespace Lumii.Driver
noncomputable section

private theorem count_link_with {D : ℕ} (hd : 2 ≤ D) {Y : Type} [Pack Y]
    (emit : ℝ × Bool → Y) (hemit : Circuit (fun x : ℝ × Bool => x) emit) :
    ∃ (E A : Part) (C : ℕ), 0 < C ∧
      ∀ (P : Machine) (T S : ℕ → ℕ), CountSolver D P T S →
        ∀ (n : ℕ) (p : Fin n → Fin D → ℤ), Function.Injective p →
          ∃ b : Bool, decision p b ∧
            RunsOn (close ((E.seq (call P)).seq A))
              (start () (points p)) ⟨words (emit ((Lens.incidence p:ℝ),b)),[],[],[]⟩
              (T (n*2)+C*(n+1)) (S (n*2)+C*(n+1)) := by
  obtain ⟨E₀, k, _, hE₀⟩ := linear_reduction hd
  let X := Σ n : ℕ, Fin n → Fin D → ℤ
  let m : X → ℕ := fun z => z.1
  let V := tape (order m) (fun z => points z.2)
  have i := Circuit.refl (fun z : X => (m z : ℝ))
  obtain ⟨N, cN, hN⟩ := header (i.pair i) V 1
  let view : ℝ × ℝ → (ℝ × ℝ) × Unit × Unit × Unit := fun u => (u, (), (), ())
  have j := Circuit.refl view
  have diff := j.fst.fst.sub j.fst.snd
  have hc : Circuit (fun u : ℝ × ℝ => (u, (), (), ()))
      (fun u => (emit (excess D u.2 u.1), (), (), ())) :=
    ((diff.pair (((Circuit.natConst view (D + 1)).le diff).decide)).trans
      (hemit.pull (fun u : ℝ × ℝ => excess D u.2 u.1))).pair j.snd
  obtain ⟨A, hA⟩ := ports_run hc
  refine ⟨N.seq (call E₀), A, cN + k + A.size + 62, by omega,
    fun P T S hp n p hin => ?_⟩
  let q := encoded hd p
  obtain ⟨enc, inj, rat, ⟨z, hz⟩, hub, iff⟩ := hE₀ n p hin
  obtain ⟨x, opt, run⟩ := hp (n * 2) q inj rat
  have val : (covered q x).length = n + Lens.incidence p :=
    le_antisymm (hub x) (hz ▸ opt z)
  let b := decide (D + 1 ≤ Lens.incidence p)
  refine ⟨b, ?_, ?_⟩
  · rw [decision, iff]
    simp only [b, decide_eq_true_eq]
    exact ⟨fun h => ⟨x, (Nat.add_le_add_left h n).trans val.ge⟩,
      fun ⟨y, hy⟩ => Nat.le_of_add_le_add_left (hy.trans (hub y))⟩
  · have dup := hN ⟨n, p⟩ []
    have enc' := enc.relocate [(n : ℝ)]
    have mid := run.relocate [(n : ℝ)]
    have post := hA (((covered q x).length : ℝ), (n : ℝ)) ⟨[], [], [], []⟩
    have he : excess D (n : ℝ) ((covered q x).length : ℝ) = ((Lens.incidence p : ℝ), b) := by
      simp [excess, val, b]
      exact_mod_cast Nat.succ_le_iff
    simp only [V, tape, order, m, len, start, ports, Quad.join, Quad.size,
      List.length_map, List.length_finRange, words_prod, words_real, words_unit,
      List.append_nil, List.cons_append, List.nil_append, List.length_cons,
      List.length_nil, pow_one, Nat.add_zero] at dup enc' mid post
    rw [he] at post
    apply close_run
    refine (((dup.join enc').join mid).join post).mono ?_ ?_ <;>
      simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one] <;> omega

theorem count_link {D : ℕ} (hd : 2 ≤ D) :
    ∃ (E A : Part) (C : ℕ), 0 < C ∧
      ∀ (P : Machine) (T S : ℕ → ℕ), CountSolver D P T S →
        ∀ (n : ℕ) (p : Fin n → Fin D → ℤ), Function.Injective p →
          ∃ b : Bool, decision p b ∧
            RunsOn (close ((E.seq (call P)).seq A))
              (start () (points p)) (incidenceOutput p [] b)
              (T (n*2)+C*(n+1)) (S (n*2)+C*(n+1)) :=
  count_link_with hd id (Circuit.refl (fun x : ℝ × Bool => x))

/-- The only output is a bit indicating whether some proper affine
hyperplane contains at least D+1 of the distinct input points. -/
def DegeneracySolver (D : ℕ) (M : Machine) (T S : ℕ → ℕ) : Prop :=
  ∀ (n : ℕ) (p : Fin n → Fin D → ℤ), Function.Injective p →
    ∃ b : Bool, decision p b ∧
      RunsOn M (start () (points p)) ⟨words b, [], [], []⟩ (T n) (S n)

theorem decision_link {D : ℕ} (hd : 2 ≤ D) :
    ∃ (E A : Part) (C : ℕ), 0 < C ∧
      ∀ (P : Machine) (T S : ℕ → ℕ), CountSolver D P T S →
        DegeneracySolver D (close ((E.seq (call P)).seq A))
          (fun n => T (n*2)+C*(n+1)) (fun n => S (n*2)+C*(n+1)) :=
  count_link_with hd Prod.snd (Circuit.refl (fun x : ℝ × Bool => x)).snd

end
end Lumii.Driver
