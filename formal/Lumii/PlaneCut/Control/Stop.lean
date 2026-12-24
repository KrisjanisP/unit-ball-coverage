import Lumii.PlaneCut.Control.Account

/-!
The controller stops at the mathematical answer on every enumeration
of the input rows. The step bound includes grouping transitions and the
actual scalar instruction transitions of each child scan. At a split or
leaf the corresponding structural charges and reserves are also included.
These last charges still require a primitive implementation.
-/

namespace Lumii.PlaneCut.Stopped
noncomputable section
open Input Control

def startCPU := Boot.start
def nextCPU := Boot.next program
def cycles := 7 + 10507 * timeConstant
def storage := 33 * spaceConstant + 81

def Reaches (L : List Row) (r : Meter) (n : ℕ) :=
  ∃ k : ℕ, (Account.work program L k : ℝ) ≤ cycles * ((n : ℝ)+1)^2 ∧
    (∀ i ≥ k, nextCPU^[i] (startCPU L) = .live (CPU.load (halt r))) ∧
    (∀ i, (Account.reserve program L i : ℝ) ≤ storage * ((n : ℝ)+1))

/-- In particular, count only the transitions and the stored numeric
states, without any local charge accounting. -/
theorem Reaches.steps {L : List Row} {r : Meter} {n : ℕ} (h : Reaches L r n) :
    ∃ k : ℕ, (k : ℝ) ≤ cycles * ((n : ℝ)+1)^2 ∧
      (∀ i ≥ k, nextCPU^[i] (startCPU L) = .live (CPU.load (halt r))) ∧
      (∀ i, (((nextCPU^[i] (startCPU L)).words.length : ℕ) : ℝ) ≤ storage * ((n : ℝ)+1)) := by
  obtain ⟨k,hk,he,hs⟩ := h
  exact ⟨k,(Nat.cast_le.mpr (Nat.le_add_right k _)).trans hk,he,
    fun i => (Nat.cast_le.mpr (Nat.le_add_right _ _)).trans (hs i)⟩

private theorem reaches {L : List Row} {n : ℕ} (hl : L.length = n)
    (ht : ((execute L).spent : ℝ) ≤ timeConstant * ((n : ℝ)+1)^2)
    (hs : ((execute L).space : ℝ) ≤ spaceConstant * ((n : ℝ)+1)) :
    Reaches L (execute L) n := by
  obtain ⟨k,hk,he,hw⟩ := Account.run_le program L
  rw [hl] at hk hw
  refine ⟨k,?_,he,?_⟩
  · have h : (Account.work program L k : ℝ) ≤
        7*((n : ℝ)+1)^2+10507*((execute L).spent : ℝ) := by exact_mod_cast hk
    unfold cycles; linarith
  · intro i
    have h : (Account.reserve program L i : ℝ) ≤
        24+10*(n : ℝ)+(33*((execute L).space : ℝ)+57) := by exact_mod_cast hw i
    unfold storage; linarith [Nat.cast_nonneg (α := ℝ) n]

/-- In the list interface identical occurrences all count. -/
theorem cpu_spec (L : List Row) (hp : ∀ r ∈ L, 0 < r.key.2)
    (hn : ∀ r ∈ L, 0 ≤ r.inside ∧ 0 ≤ r.outside) :
    ∃ r : Meter, Reaches L r L.length ∧ r.answer.2 = rowScore L r.answer.1 ∧
      ∀ x, rowScore L x ≤ r.answer.2 := by
  obtain ⟨he,hx,ht,hs⟩ := execute_spec L hp hn
  exact ⟨execute L,reaches rfl ht hs,he,hx⟩

/-- Positive squared radii and two nonnegative weights per original
index are the only geometric assumptions. No ordering promise is used. -/
theorem cpu_indexed {α : Type*} (A : Finset α) (f : α → Key) (w v : α → ℝ)
    {L : List Row} (hl : L.Perm (rows A f w v))
    (hp : ∀ i ∈ A, 0 < (f i).2) (hn : ∀ i ∈ A, 0 ≤ w i ∧ 0 ≤ v i) :
    ∃ r : Meter, Reaches L r A.card ∧ r.answer = indexed A f w v ∧
      r.answer.2 = inputScore A f w v r.answer.1 ∧
      ∀ x, inputScore A f w v x ≤ r.answer.2 := by
  obtain ⟨he,ht,hs⟩ := execute_indexed A f w v hl hp
  have hlen : L.length = A.card := hl.length_eq.trans (by simp [rows])
  refine ⟨execute L,reaches hlen ht hs,he,?_⟩
  rw [he]
  exact indexed_spec A f w v hp hn

end
end Lumii.PlaneCut.Stopped
