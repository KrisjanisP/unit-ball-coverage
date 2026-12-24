import Lumii.PlaneCut.Ram.Conflict

namespace Lumii.PlaneCut.Ram

variable {n : ℕ}

/-- Additional stack slots needed by the fixed postfix evaluation order. -/
def Expr.peak : Expr n → ℕ
  | .load _ | .zero | .one => 1
  | .root x => max x.peak 1
  | .add x y | .sub x y | .mul x y | .div x y => max x.peak (1 + y.peak)
  | .le x y a b => max x.peak (max (1 + y.peak) (max (2 + a.peak) (3 + b.peak)))

private def PrefixDepth (v : Fin n → ℝ) (s : List ℝ) (k : ℕ) (c : List (Inst n)) : Prop :=
  ∀ p : List (Inst n), p <+: c → ∃ t, run v p s = some t ∧ t.length ≤ k

private theorem PrefixDepth.mono {v : Fin n → ℝ} {s : List ℝ} {k l : ℕ} {c : List (Inst n)}
    (h : PrefixDepth v s k c) (hle : k ≤ l) : PrefixDepth v s l c := by
  intro p hp
  obtain ⟨t, ht, hlen⟩ := h p hp
  exact ⟨t, ht, hlen.trans hle⟩

private theorem prefixDepth_nil (v : Fin n → ℝ) (s : List ℝ) (k : ℕ)
    (hs : s.length ≤ k) : PrefixDepth v s k [] := by
  intro p hp
  have h : p = [] := hp.eq_of_length_le (Nat.zero_le _)
  subst p
  exact ⟨s, rfl, hs⟩

private theorem prefixDepth_append (x : Expr n) {v : Fin n → ℝ} {s : List ℝ} {k : ℕ}
    {q : List (Inst n)} (hx : PrefixDepth v s k x.code)
    (hq : PrefixDepth v (x.val v :: s) k q) : PrefixDepth v s k (x.code ++ q) := by
  intro p hp
  rcases List.prefix_or_prefix_of_prefix hp (List.prefix_append x.code q) with h | h
  · exact hx p h
  · obtain ⟨r, rfl⟩ := h
    have hr : r <+: q := (List.prefix_self_append_iff).mp hp
    obtain ⟨t, ht, hlen⟩ := hq r hr
    refine ⟨t, ?_, hlen⟩
    rw [run_append, x.run_code]
    exact ht

-- Only the whole expression reaches the final instruction.
private theorem prefixDepth_finish (e : Expr n) {v : Fin n → ℝ} {s : List ℝ} {k : ℕ}
    {c : List (Inst n)} {i : Inst n} (he : e.code = c ++ [i])
    (hc : PrefixDepth v s k c) (hk : s.length + 1 ≤ k) : PrefixDepth v s k e.code := by
  intro p hp
  rw [he] at hp
  by_cases h : p.length ≤ c.length
  · exact hc p ((List.isPrefix_append_of_length h).mp hp)
  · have hfull : p = e.code := by
      rw [he]
      apply hp.eq_of_length_le
      simp only [List.length_append, List.length_cons, List.length_nil]
      omega
    subst p
    exact ⟨e.val v :: s, e.run_code v s, hk⟩

/-- Every prefix runs without underflow and respects the compositional bound. -/
theorem Expr.peak_spec (e : Expr n) (v : Fin n → ℝ) (s : List ℝ) (p : List (Inst n))
    (hp : p <+: e.code) : ∃ t, run v p s = some t ∧ t.length ≤ s.length + e.peak := by
  suffices h : PrefixDepth v s (s.length + e.peak) e.code from h p hp
  clear p hp
  induction e generalizing s with
  | load i | zero | one =>
      apply prefixDepth_finish _ (c := []) rfl
      · exact prefixDepth_nil v s _ (Nat.le_succ _)
      · exact le_rfl
  | root x hx =>
      apply prefixDepth_finish _ rfl
      · exact (hx s).mono (by simp only [Expr.peak]; omega)
      · simp only [Expr.peak]
        omega
  | add x y hx hy | sub x y hx hy | mul x y hx hy | div x y hx hy =>
      apply prefixDepth_finish _ rfl
      · exact prefixDepth_append x ((hx s).mono (by simp only [Expr.peak]; omega))
          ((hy _).mono (by simp only [Expr.peak, List.length_cons]; omega))
      · simp only [Expr.peak]
        omega
  | le x y a b hx hy ha hb =>
      apply prefixDepth_finish _ rfl
      · rw [List.append_assoc, List.append_assoc]
        refine prefixDepth_append x ((hx s).mono ?_) (prefixDepth_append y ((hy _).mono ?_)
          (prefixDepth_append a ((ha _).mono ?_) ((hb _).mono ?_))) <;>
          simp only [Expr.peak, List.length_cons] <;> omega
      · simp only [Expr.peak]
        omega

theorem pay_peak : payExpr.peak = 6 := by decide

theorem Conflict.test_peak : Conflict.test.peak = 54 := by decide

end Lumii.PlaneCut.Ram
