import Lumii.Localize.Exchange

/-! Two first-stop calls on the same eight data cells. The jump ROM used
here leaves the entire reloaded file unchanged by construction. -/

namespace MaxCover.ReuseSpec
open Lumii.PlaneCut.Ram.Rewrite
open Lumii.Driver.Addressed Lumii.Driver.Addressed.Primitive
open Flat.Exchange

variable {b : ℕ}

private theorem jump_trace (x : Store b) (fits : ∀ a, x.top a ≤ b) :
    let r := Flat.flatten [.jump 1]
    ∃ f, Flat.Trace r x f ∧ (∀ i, Flat.Safe r (f i)) ∧
      (f 0).pc ≠ r.stop ∧ (f 1).pc = r.stop ∧ (f 1).file = x ∧
      ∀ i ≥ 1, f i = f 1 := by
  intro r
  let f : ℕ → Flat.State r.size b
    | 0 => ⟨r.start,x⟩
    | _+1 => ⟨r.stop,x⟩
  have hj : r.code[r.start] = .jump r.stop :=
    Flat.code_locate (entry_mem [.jump 1] 0 x)
  have hs : r.code[r.stop] = .stop := (Flat.stop_iff [.jump 1] _).mpr rfl
  refine ⟨f, ⟨rfl, ?_⟩, ?_, ?_, rfl, rfl, ?_⟩
  · intro i
    cases i <;> simp only [Flat.Step, f, hj, hs]
  · intro i
    cases i <;> simp [Flat.Safe, f, hj, hs, fits]
  · intro h
    have he := (Flat.stop_iff [.jump 1] r.start).mpr h
    rw [hj] at he
    cases he
  · rintro (_|i) hi
    · omega
    · rfl

private theorem jump_runs (u : Stacks) (fits : ∀ a, (reloadPile u a).length ≤ b) :
    Flat.Runs (Flat.flatten [.jump 1]) u u 1 b := by
  let init := u.store 0 (fun _ => 0)
  refine ⟨Flat.stop_iff _, fun unused tmp addr =>
    cut_represents (x := load init unused) (b := b) fits (decode_load init unused) tmp addr, ?_⟩
  intro x hx
  obtain ⟨f, hf, hs, _, hpc, he, stable⟩ := jump_trace x hx.2.1
  exact ⟨f, hf, hs, 1, le_rfl, fun _ => 0, hpc, he.symm ▸ hx, stable⟩

/-- This particular ROM stops after one primitive transition, with no writes. -/
theorem jump_call (u : Stacks) (x : Store b) (fits : ∀ a, (reloadPile u a).length ≤ b) :
    Call (Flat.flatten [.jump 1]) u x (reload u x) 1 ∧ readback (reload u x) = u := by
  have h := jump_runs u fits
  have hx := reload_represents h x
  obtain ⟨f, hf, hs, hne, hpc, he, stable⟩ := jump_trace (reload u x) hx.2.1
  refine ⟨⟨h.1, hx, reloadWrites_lt h, reloadWrites_nodup u,
    fun _ => readAddresses_lt hx, readAddresses_nodup hx,
    f, hf, hs, hpc, ?_, he, stable⟩, readback_eq hx⟩
  intro k hk
  rw [Nat.lt_one_iff.mp hk]
  exact hne

/-- Stop self-loops cannot be charged as a later first stop. -/
theorem no_later_stop (u : Stacks) (x y : Store b) (fits : ∀ a, (reloadPile u a).length ≤ b)
    {j : ℕ} (hj : 1 < j) : ¬ Call (Flat.flatten [.jump 1]) u x y j := by
  intro h
  exact hj.ne (call_unique (jump_call u x fits).1 h).2

/-- Shorten the data lane and reverse the left lane. Address 4 holds the
old data top at handoff; the second load neither clears it nor uses the
out-of-range scratch address. The second output scan skips the old top. -/
theorem two_calls (seed : Store 2) (offset : ℕ) :
    let r := Flat.flatten [.jump 1]
    let x := {seed with addr := 8 + offset}
    let u : Stacks := ⟨[11,12],[21,22],[],[]⟩
    let v : Stacks := ⟨[31],[22,21],[],[]⟩
    ∃ y z : Store 2,
      Call r u x y 1 ∧ Call r v y z 1 ∧
      readAddresses y = [4,0,5,1] ∧ readback y = u ∧
      readAddresses z = [0,5,1] ∧ readback z = v ∧
      (4,11) ∈ reloadWrites u ∧ y.mem 4 = 11 ∧
      4 ∉ (reloadWrites v).map Prod.fst ∧ (reload v y).mem 4 = y.mem 4 ∧
      4*2 ≤ y.addr ∧ (reload v y).addr = y.addr := by
  intro r x u v
  have hu : ∀ a, (reloadPile u a).length ≤ 2 := by
    rintro (_|i)
    · decide
    · fin_cases i <;> decide
  have hv : ∀ a, (reloadPile v a).length ≤ 2 := by
    rintro (_|i)
    · decide
    · fin_cases i <;> decide
  let y := reload u x
  obtain ⟨h₁, out₁⟩ := jump_call u x hu
  obtain ⟨h₂, out₂⟩ := jump_call v y hv
  have wrote : (4,11) ∈ reloadWrites u := List.mem_cons_of_mem _ List.mem_cons_self
  have skipped : 4 ∉ (reloadWrites v).map Prod.fst := by decide
  exact ⟨y, reload v y, h₁, h₂, rfl, out₁, rfl, out₂, wrote,
    reload_mem_written u x 4 11 wrote, skipped, reload_mem_unwritten v y 4 skipped,
    Nat.le_add_right 8 offset, reload_addr v y⟩

end MaxCover.ReuseSpec
