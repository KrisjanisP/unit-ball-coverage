import Mathlib.Data.Nat.Basic

/-! Accounting for a two-sided search that consumes a seed in a pending interval. -/

namespace Lumii.SplitSchedule

/-- A successful side consumes its entire interval. An abort may leave zero cells. -/
inductive Side where
  | hit
  | wide (remaining : ℕ)

def Side.remaining : Side → ℕ
  | .hit => 0
  | .wide n => n

def Side.charge : Side → ℕ
  | .hit => 0
  | .wide _ => 1

def Side.pending (s : Side) : List ℕ :=
  if s.remaining = 0 then [] else [s.remaining]

private theorem side_length (s : Side) : s.pending.length ≤ s.charge := by
  cases s with
  | hit => simp [Side.pending, Side.remaining, Side.charge]
  | wide n => by_cases h : n = 0 <;> simp [Side.pending, Side.remaining, Side.charge, h]

/-- `Trace a b seeds cw ccw` records any finite prefix. Each step selects one
interval at any position, consumes its seed, and puts back the two remainders.
No restriction on which seed to choose or on which sides can abort. -/
inductive Trace : List ℕ → List ℕ → ℕ → ℕ → ℕ → Prop where
  | stop (a) : Trace a a 0 0 0
  | step {pre post last : List ℕ} {l r seeds cw ccw : ℕ} (s t : Side)
      (hs : s.remaining ≤ l) (ht : t.remaining ≤ r)
      (rest : Trace (pre ++ s.pending ++ t.pending ++ post) last seeds cw ccw) :
      Trace (pre ++ (l + 1 + r) :: post) last (seeds + 1)
        (cw + s.charge) (ccw + t.charge)

/-- The pending component count pays for each seed unless a side aborts.
The bound holds before termination as well as at the end. -/
theorem seed_potential {a b seeds cw ccw} (h : Trace a b seeds cw ccw) :
    seeds + b.length ≤ a.length + cw + ccw := by
  induction h with
  | stop => simp
  | step s t _ _ _ ih =>
    simp only [List.length_append, List.length_cons] at ih ⊢
    have := side_length s
    have := side_length t
    omega

theorem single_component_seed_guard {n b seeds cw ccw} (h : Trace [n] b seeds cw ccw)
    (hcw : cw ≤ 23) (hccw : ccw ≤ 23) : seeds ≤ 47 := by
  have hp := seed_potential h
  simp only [List.length_cons, List.length_nil] at hp
  omega

end Lumii.SplitSchedule
