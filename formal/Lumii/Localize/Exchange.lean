import Lumii.Localize.Reload
import Lumii.Localize.Readback

/-!
A call reuses the backing store and returns its file at the first stop.
Input writes and output reads are external to the primitive trace.
-/

open Lumii.PlaneCut.Ram.Rewrite

namespace Lumii.Driver.Addressed.Primitive.Flat.Exchange

variable {b : ℕ}

/-- The two scans have distinct addresses within each scan. The output
is determined by the stopped file, with no supplied output stacks. -/
def Call (r : ROM) (u : Stacks) (x y : Store b) (j : ℕ) : Prop :=
  (∀ i : Fin r.size, r.code[i] = Instr.stop ↔ i = r.stop) ∧
  (reload u x).Represents (u.store 0 (fun _ => 0)) ∧
  (∀ i ∈ (reloadWrites u).map Prod.fst, i < 4*b) ∧
  ((reloadWrites u).map Prod.fst).Nodup ∧
  (∀ i ∈ readAddresses y, i < 4*b) ∧
  (readAddresses y).Nodup ∧
  ∃ f, Trace r (reload u x) f ∧ (∀ i, Safe r (f i)) ∧
    (f j).pc = r.stop ∧ (∀ k < j, (f k).pc ≠ r.stop) ∧
    (f j).file = y ∧ ∀ i ≥ j, f i = f j

/-- One allowance for setup in addition to the two external scans. -/
def traffic (u : Stacks) (y : Store b) :=
  (reloadWrites u).length + (readAddresses y).length + 1

theorem call_traffic (u : Stacks) (y : Store b) :
    traffic u y = u.size + (readback y).size + 1 := by
  simp [traffic, reloadWrites_length, readAddresses, readback, Quad.size, Nat.add_assoc]

variable {r : ROM} {u v : Stacks} {t : ℕ}

theorem call_exists (h : Runs r u v t b) (x : Store b) :
    ∃ (y : Store b) (j : ℕ), Call r u x y j ∧ j ≤ t ∧ readback y = v ∧
      traffic u y = u.size + v.size + 1 := by
  have hx := reload_represents h x
  obtain ⟨f, hf, hs, n, hn, w, hstop, hout, _⟩ := h.2.2 _ hx
  have reached : ∃ k, (f k).pc = r.stop := ⟨n, hstop⟩
  let j := Nat.find reached
  have hj : (f j).pc = r.stop := Nat.find_spec reached
  have hjn : j ≤ n := Nat.find_min' reached hstop
  have stable : ∀ i ≥ j, f i = f j := by
    intro i hi
    induction i, hi using Nat.le_induction with
    | base => rfl
    | succ k _ ih =>
      have step := hf.2 k
      rw [Step, ih, (h.1 _).mpr hj] at step
      exact step
  rw [stable n hjn] at hout
  have hy := readback_eq hout
  refine ⟨(f j).file, j, ?_, hjn.trans hn, hy, ?_⟩
  · exact ⟨h.1, hx, reloadWrites_lt h, reloadWrites_nodup u,
      fun _ => readAddresses_lt hout, readAddresses_nodup hout,
      f, hf, hs, hj, fun _ hk => Nat.find_min reached hk, rfl, stable⟩
  · rw [call_traffic, hy]

theorem call_unique {x y y' : Store b} {j j' : ℕ}
    (h : Call r u x y j) (h' : Call r u x y' j') : y = y' ∧ j = j' := by
  obtain ⟨_, _, _, _, _, _, f, hf, _, hj, hmin, hy, _⟩ := h
  obtain ⟨_, _, _, _, _, _, g, hg, _, hj', hmin', hy', _⟩ := h'
  obtain rfl := Trace.unique hf hg
  have he : j = j' := le_antisymm
    (le_of_not_gt fun hlt => hmin _ hlt hj')
    (le_of_not_gt fun hlt => hmin' _ hlt hj)
  subst j'
  exact ⟨hy.symm.trans hy', rfl⟩

end Lumii.Driver.Addressed.Primitive.Flat.Exchange
