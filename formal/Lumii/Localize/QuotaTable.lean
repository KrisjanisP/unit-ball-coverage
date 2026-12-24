import Mathlib

/-!
Group offers by reported count, then compare the winners over a suffix.
An offer may undercount its witness. Breaking cost ties by larger count
makes the returned count exact whenever the offers dominate.
-/

namespace Lumii.Localize.Profile

noncomputable section

variable {X : Type}

def Dominates (level : X → ℕ) (cost : X → ℝ) (L : List (X × ℕ)) : Prop :=
  (∀ u ∈ L, u.2 ≤ level u.1) ∧ ∀ x, ∃ u ∈ L, level x ≤ u.2 ∧ cost u.1 ≤ cost x

def choose (cost : X → ℝ) : Option (X × ℕ) → Option (X × ℕ) → Option (X × ℕ)
  | none, b => b
  | a, none => a
  | some u, some v =>
    if cost u.1 ≤ cost v.1 ∧ (cost v.1 = cost u.1 → v.2 ≤ u.2) then some u else some v

def collect (cost : X → ℝ) (L : List (X × ℕ)) : ℕ → Option (X × ℕ) :=
  L.foldl (fun t u => Function.update t u.2 (choose cost (t u.2) (some u))) (fun _ => none)

def suffix (cost : X → ℝ) (t : ℕ → Option (X × ℕ)) (q len : ℕ) : Option (X × ℕ) :=
  match len with
  | 0 => none
  | n + 1 => choose cost (t q) (suffix cost t (q + 1) n)

def lookup (cost : X → ℝ) (L : List (X × ℕ)) (N q : ℕ) :=
  suffix cost (collect cost L) q (N + 1 - q)

private def Ahead (cost : X → ℝ) (u v : X × ℕ) : Prop :=
  cost u.1 ≤ cost v.1 ∧ (cost v.1 = cost u.1 → v.2 ≤ u.2)

private theorem Ahead.trans {cost : X → ℝ} {u v w : X × ℕ}
    (h : Ahead cost u v) (g : Ahead cost v w) : Ahead cost u w := by
  refine ⟨h.1.trans g.1, fun he => ?_⟩
  have hv := le_antisymm (g.1.trans he.le) h.1
  exact (g.2 (he.trans hv.symm)).trans (h.2 hv)

private theorem ahead_of_not {cost : X → ℝ} {u v : X × ℕ}
    (h : ¬ Ahead cost u v) : Ahead cost v u := by
  rcases lt_trichotomy (cost u.1) (cost v.1) with hl | he | hg
  · exact (h ⟨hl.le, fun e => (hl.ne e.symm).elim⟩).elim
  · exact ⟨he.ge, fun _ => le_of_not_ge fun hn => h ⟨he.le, fun _ => hn⟩⟩
  · exact ⟨hg.le, fun e => (hg.ne e.symm).elim⟩

private def BestOn (cost : X → ℝ) (P : X × ℕ → Prop) : Option (X × ℕ) → Prop
  | none => ∀ u, ¬ P u
  | some u => P u ∧ ∀ v, P v → Ahead cost u v

private theorem choose_best {cost : X → ℝ} {P Q : X × ℕ → Prop} {a b : Option (X × ℕ)}
    (ha : BestOn cost P a) (hb : BestOn cost Q b) :
    BestOn cost (fun u => P u ∨ Q u) (choose cost a b) := by
  cases a <;> cases b <;> simp only [choose, BestOn] at *
  · exact fun u => not_or.mpr ⟨ha u, hb u⟩
  · exact ⟨Or.inr hb.1, fun v hv => hb.2 v (hv.resolve_left (ha v))⟩
  · exact ⟨Or.inl ha.1, fun v hv => ha.2 v (hv.resolve_right (hb v))⟩
  · split_ifs with h
    · exact ⟨Or.inl ha.1, fun v hv => hv.elim (ha.2 v) (fun g => Ahead.trans h (hb.2 v g))⟩
    · exact ⟨Or.inr hb.1, fun v hv =>
        hv.elim (fun g => (ahead_of_not h).trans (ha.2 v g)) (hb.2 v)⟩

private theorem fold_spec (cost : X → ℝ) (L : List (X × ℕ)) (P : X × ℕ → Prop)
    (t : ℕ → Option (X × ℕ)) (ht : ∀ i, BestOn cost (fun u => P u ∧ u.2 = i) (t i)) :
    ∀ i, BestOn cost (fun u => (P u ∨ u ∈ L) ∧ u.2 = i)
      (L.foldl (fun s u => Function.update s u.2 (choose cost (s u.2) (some u))) t i) := by
  induction L generalizing P t with
  | nil => simpa using ht
  | cons a L ih =>
    let s := Function.update t a.2 (choose cost (t a.2) (some a))
    have hs (i : ℕ) : BestOn cost (fun u => (P u ∨ u = a) ∧ u.2 = i) (s i) := by
      by_cases hi : i = a.2
      · subst i
        have ha : BestOn cost (fun u => u = a ∧ u.2 = a.2) (some a) := by
          refine ⟨⟨rfl, rfl⟩, ?_⟩
          rintro _ ⟨rfl, _⟩
          exact ⟨le_rfl, fun _ => le_rfl⟩
        simpa only [s, Function.update_self, ← or_and_right] using choose_best (ht a.2) ha
      · have he : (fun u => (P u ∨ u = a) ∧ u.2 = i) = (fun u => P u ∧ u.2 = i) := by
          funext u
          apply propext
          exact ⟨fun h => ⟨h.1.resolve_right (fun e => hi (h.2.symm.trans (congrArg Prod.snd e))),
            h.2⟩, fun h => ⟨Or.inl h.1, h.2⟩⟩
        rw [he, show s i = t i from Function.update_of_ne hi _ _]
        exact ht i
    simpa only [List.foldl_cons, List.mem_cons, or_assoc] using ih _ s hs

private theorem collect_spec (cost : X → ℝ) (L : List (X × ℕ)) (i : ℕ) :
    BestOn cost (fun u => u ∈ L ∧ u.2 = i) (collect cost L i) := by
  simpa only [collect, false_or] using
    fold_spec cost L (fun _ => False) (fun _ => none) (by simp [BestOn]) i

private theorem suffix_spec (cost : X → ℝ) (L : List (X × ℕ)) (q len : ℕ) :
    BestOn cost (fun u => u ∈ L ∧ q ≤ u.2 ∧ u.2 < q + len)
      (suffix cost (collect cost L) q len) := by
  induction len generalizing q with
  | zero =>
    rw [suffix, BestOn]
    rintro u ⟨_, hq, hu⟩
    omega
  | succ n ih =>
    have he : (fun u => u ∈ L ∧ q ≤ u.2 ∧ u.2 < q + (n + 1)) =
        (fun u => (u ∈ L ∧ u.2 = q) ∨ (u ∈ L ∧ q + 1 ≤ u.2 ∧ u.2 < q + 1 + n)) := by
      funext u
      rw [← and_or_left]
      exact propext (and_congr_right fun _ => by omega)
    rw [suffix, he]
    exact choose_best (collect_spec cost L q) (ih (q + 1))

theorem lookup_spec {level : X → ℕ} {cost : X → ℝ} {L : List (X × ℕ)} {N : ℕ}
    (hd : Dominates level cost L) (hb : ∀ x, level x ≤ N) (q : ℕ) :
    match lookup cost L N q with
    | none => ∀ x, level x < q
    | some u => u ∈ L ∧ u.2 = level u.1 ∧ q ≤ u.2 ∧
        ∀ x, q ≤ level x → cost u.1 ≤ cost x ∧ (cost x = cost u.1 → level x ≤ u.2) := by
  have offer (x : X) (hx : q ≤ level x) :
      ∃ v, (v ∈ L ∧ q ≤ v.2 ∧ v.2 < q + (N + 1 - q)) ∧ Ahead cost v (x, level x) := by
    obtain ⟨v, hv, hl, hc⟩ := hd.2 x
    have hn := (hd.1 v hv).trans (hb v.1)
    exact ⟨v, ⟨hv, hx.trans hl, by omega⟩, hc, fun _ => hl⟩
  have h := suffix_spec cost L q (N + 1 - q)
  change BestOn cost _ (lookup cost L N q) at h
  cases e : lookup cost L N q with
  | none =>
    rw [e, BestOn] at h
    intro x
    by_contra! hx
    obtain ⟨v, hv, _⟩ := offer x hx
    exact h v hv
  | some u =>
    rw [e, BestOn] at h
    have best (x : X) (hx : q ≤ level x) : Ahead cost u (x, level x) := by
      obtain ⟨v, hv, hg⟩ := offer x hx
      exact (h.2 v hv).trans hg
    have hu := hd.1 u h.1.1
    have hq := h.1.2.1
    exact ⟨h.1.1, le_antisymm hu ((best u.1 (hq.trans hu)).2 rfl), hq, best⟩

end

end Lumii.Localize.Profile
