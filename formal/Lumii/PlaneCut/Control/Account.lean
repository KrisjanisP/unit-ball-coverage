import Lumii.PlaneCut.Control.Launch

/-!
Charges at the actual entry transitions of the two remaining local calls.
The time already paid is additive. On a return, combine the child's peak
with previous siblings by maximum, and only then add the parent's reserve.
These potentials are used only in the proof, not as stored fields.
-/

namespace Lumii.PlaneCut.Control
noncomputable section
open Input Direct

namespace Account

/-- Local call charges. No work is debited on the internal instruction
steps of the controller, or a carry. -/
def call (P : Program) : Job → ℕ × ℕ
  | .enter 0 D c _ b a =>
    let m := (D.leaf c.expand b a).2
    (m,m)
  | .enter (_+1) D c l b a =>
    if (D.data.length : ℝ) ≤ l/P.param.ρ then (0,0) else
      let z := P.stage D c.expand b a
      (z.spent,z.space)
  | _ => (0,0)

def debit (P : Program) : Boot → ℕ × ℕ
  | .live x => call P x.state.1
  | _ => (0,0)

private def paid : Job → ℕ
  | .visit w => w.acc.spent
  | .done r => r.spent
  | _ => 0

private def pending : List Frame → ℕ
  | [] => 0
  | .root t _::S => t + pending S
  | .carry k::S => 1+k + pending S
  | .more w::S => w.acc.spent + pending S

private def total (s : State) := paid s.1 + pending s.2

private def used : Job → ℕ
  | .visit w => w.localSpace+w.acc.space
  | .done r => r.space
  | _ => 0

private def peak : List Frame → ℕ → ℕ
  | [], m => m
  | .root _ s::S, m => peak S (s+m)
  | .carry _::S, m => peak S (1+m)
  | .more w::S, m => peak S (w.localSpace + max m w.acc.space)

private def water (s : State) := peak s.2 (used s.1)

private theorem mono (S : List Frame) {a b : ℕ} (h : a ≤ b) : peak S a ≤ peak S b := by
  induction S generalizing a b with
  | nil => exact h
  | cons f S ih => cases f <;> simp only [peak] <;> apply ih <;> omega

private theorem covers (S : List Frame) (a : ℕ) : a ≤ peak S a := by
  induction S generalizing a with
  | nil => exact le_rfl
  | cons f S ih => cases f <;> simp only [peak] <;> apply le_trans _ (ih _) <;> omega

variable (P : Program)

private theorem step_total (s : State) :
    total s + (call P s.1).1 ≤ total (tick P s) := by
  fun_cases tick P s <;>
    simp +zetaDelta [total,paid,pending,call,Meter.append,halt, *] at * <;> omega

private theorem step_water (s : State) :
    max (water s) (call P s.1).2 ≤ water (tick P s) := by
  fun_cases tick P s <;>
    simp +zetaDelta [water,used,peak,call,Meter.append,halt, *] at *
  all_goals try exact mono _ (by omega)
  all_goals refine ⟨mono _ (by omega),?_⟩
  all_goals apply le_trans _ (covers _ _); omega

private def spent : Boot → ℕ
  | .live x => total x.state
  | _ => 0

private def space : Boot → ℕ
  | .live x => water x.state
  | _ => 0

private theorem progress (s : Boot) :
    spent s + (debit P s).1 ≤ spent (Boot.next P s) ∧
      max (space s) (debit P s).2 ≤ space (Boot.next P s) := by
  cases s with
  | live x =>
    simp only [spent,space,debit,Boot.next]
    rcases CPU.cycle_cases P x with h | ⟨c,a,b,S,ha,hb⟩
    · rw [h]; exact ⟨step_total P _,step_water P _⟩
    · rw [ha,hb]
      simp [total,water,paid,used,call]
  | _ => simp only [spent,space,debit]; omega

def trace (L : List Row) (i : ℕ) := (Boot.next P)^[i] (Boot.start L)
def charges (L : List Row) (j : ℕ) :=
  ∑ i ∈ Finset.range j, (debit P (trace P L i)).1

private theorem prefix_bounds (L : List Row) (j : ℕ) :
    charges P L j ≤ spent (trace P L j) ∧ Monotone (fun i => spent (trace P L i)) ∧
      Monotone (fun i => space (trace P L i)) := by
  have h (i : ℕ) := progress P (trace P L i)
  have he (i : ℕ) : Boot.next P (trace P L i) = trace P L (i+1) :=
    (Function.iterate_succ_apply' ..).symm
  simp only [he,max_le_iff] at h
  refine ⟨?_,monotone_nat_of_le_succ (fun i => (Nat.le_add_right ..).trans (h i).1),
    monotone_nat_of_le_succ (fun i => (h i).2.1)⟩
  induction j with
  | zero => simp [charges]
  | succ j ih =>
    rw [charges,Finset.sum_range_succ]
    exact (Nat.add_le_add_right ih _).trans (h j).1

/-- For every prefix, not just at termination: the sum of the split
and leaf charges and the reserve of the current call fit the same run. -/
theorem calls_le (L : List Row) (j : ℕ) :
    charges P L j ≤ (P.execute L).spent ∧
      (debit P (trace P L j)).2 ≤ (P.execute L).space := by
  obtain ⟨k,_,he,_⟩ := Boot.execute P L
  obtain ⟨hc,hm,hs⟩ := prefix_bounds P L j
  have h := (progress P (trace P L j)).2
  rw [← show trace P L (j+1) = Boot.next P (trace P L j) from Function.iterate_succ_apply' ..] at h
  have e : trace P L (j+1+k) = .live (CPU.load (halt (P.execute L))) := he _ (by omega)
  have t := hc.trans (hm (by omega : j ≤ j+1+k))
  have u := (max_le_iff.mp h).2.trans (hs (by omega : j+1 ≤ j+1+k))
  simp only [e] at t u
  simpa only [spent,total,paid,space,water,used,pending,peak,CPU.load,halt,add_zero] using And.intro t u

/-- Controller cycles plus the local charges of all preceding entries. -/
def work (L : List Row) (j : ℕ) := j + charges P L j
def reserve (L : List Row) (i : ℕ) :=
  (trace P L i).words.length + (debit P (trace P L i)).2

/-- Count each controller transition once and add the split and leaf
charges at the actual calls. Combine the current call's reserve with
the whole encoded controller state at the same instant. -/
theorem run_le (L : List Row) :
    let r := P.execute L
    ∃ k, work P L k ≤ 7*(L.length+1)^2 + 10507*r.spent ∧
      (∀ i ≥ k, trace P L i = .live (CPU.load (halt r))) ∧
      ∀ i, reserve P L i ≤ 24+10*L.length+(33*r.space+57) := by
  obtain ⟨k,hk,he,hw⟩ := Boot.execute P L
  refine ⟨k,?_,he,?_⟩
  · have := (calls_le P L k).1
    unfold work; omega
  · intro i
    have := (calls_le P L i).2
    have h : (trace P L i).words.length ≤ 24+10*L.length+(32*(P.execute L).space+57) := hw i
    unfold reserve; omega

end Account
end
end Lumii.PlaneCut.Control
