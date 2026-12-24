import Lumii.Localize.AddressVisit

/-!
The addressed tree and queue determine the emitted windows and path counts.
A walk may have slack in either budget, but its ordered trace is unique.
-/

open Lumii.SphereChart
namespace Lumii.Localize.Implicit.Addressed
noncomputable section
open scoped Classical

variable {n : ℕ} {v : Record n → ℝ} {get : Tag n → ℕ → Option (Tag n)}

theorem pull_unique {a : ℝ} {t : Tree n} {L u k L' u' k'}
    (h : Pull v get a t L u k) (h' : Pull v get a t L' u' k') :
    L = L' ∧ u = u' ∧ k = k' := by
  induction h generalizing L' u' k' with
  | done he =>
    cases h' with
    | done => exact ⟨rfl,rfl,rfl⟩
    | above he' | step he' => simp [he] at he'
  | above he hi =>
    cases h' with
    | done he' => simp [he] at he'
    | above => exact ⟨rfl,rfl,rfl⟩
    | step he' hi' =>
      obtain rfl := Option.some.inj (he.symm.trans he')
      exact (not_lt_of_ge hi' hi).elim
  | step he hi _ ih =>
    cases h' with
    | done he' => simp [he] at he'
    | above he' hi' =>
      obtain rfl := Option.some.inj (he.symm.trans he')
      exact (not_lt_of_ge hi hi').elim
    | step he' _ hs' =>
      obtain rfl := Option.some.inj (he.symm.trans he')
      obtain ⟨rfl,rfl,rfl⟩ := ih hs'
      exact ⟨rfl,rfl,rfl⟩

theorem emit_unique {t : Tree n} {Q G k G' k'}
    (h : Emit v get t Q G k) (h' : Emit v get t Q G' k') :
    G = G' ∧ k = k' := by
  induction h generalizing G' k' with
  | done he =>
    cases h' with
    | done => exact ⟨rfl,rfl⟩
    | step ha => simp [he] at ha
  | step ha hf _ ih =>
    cases h' with
    | done he => simp [he] at ha
    | step ha' hf' hs' =>
      obtain rfl := Option.some.inj (ha.symm.trans ha')
      obtain ⟨rfl,rfl,rfl⟩ := pull_unique hf hf'
      obtain ⟨rfl,rfl⟩ := ih hs'
      exact ⟨rfl,rfl⟩

theorem walk_unique {p : Fin n → Space} {J : Axes} {Ds : List Table}
    {U : List (Tag n)} {V V' : List (List (Edge n))} {t b t' b' : ℕ}
    (h : Walk p J Ds U V t b) (h' : Walk p J Ds U V' t' b') : V = V' := by
  induction J generalizing Ds U V V' t b t' b' with
  | nil =>
    cases Ds with
    | cons => simp only [Walk] at h
    | nil =>
      rw [Walk] at h h'
      exact h.2.1.trans h'.2.1.symm
  | cons j J ih =>
    cases Ds with
    | nil => simp only [Walk] at h
    | cons D Ds =>
      by_cases hl : J.length = Ds.length
      · rw [Walk,ite_eq_left hl] at h h'
        obtain ⟨G,k,F,T,S,he,hv,hx,_⟩ := h
        obtain ⟨G',k',F',T',S',he',hv',hx',_⟩ := h'
        obtain rfl := (emit_unique he he').1
        rw [hv,hv']
        exact List.flatMap_congr fun X hm => ih (hx X hm) (hx' X hm)
      · rw [Walk,ite_eq_right hl] at h
        exact h.elim

theorem walk_eq_online (p B : Fin n → Space) (hi : Function.Injective B)
    (hg : ∀ i k j, B i j < B k j → B i j + 1 < B k j)
    {V : List (List (Edge n))} {t b : ℕ}
    (h : Walk p (List.finRange 3) (tables B [] (List.finRange 3)) (initial n) V t b) :
    V = online p B :=
  walk_unique h (walk_online p B hi hg)

end
end Lumii.Localize.Implicit.Addressed
