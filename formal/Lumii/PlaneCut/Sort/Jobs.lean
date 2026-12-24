import Lumii.PlaneCut.Sort.Merge
import Lumii.PlaneCut.Stopped

/-!
Use the same comparison-counting merge sort for finite-set scans and
for the edge event stream. A job stores the input length and the actual
comparison count, not the upper bound. An empty job makes no comparisons.
-/

open Lumii.SphereChart

namespace Lumii.PlaneCut.Sort
noncomputable section
open scoped Classical

structure Job where
  size : ℕ
  calls : ℕ
  bound : calls ≤ size * Nat.clog 2 size

def job {α : Type*} (le : α → α → Bool) (L : List α) : Job :=
  ⟨L.length, (run le L).2, (run_spec le L).2⟩

def ordered {α : Type*} [LinearOrder α] (S : Finset α) :=
  run (fun a b => decide (a ≤ b)) S.toList

theorem ordered_spec {α : Type*} [LinearOrder α] (S : Finset α) :
    (ordered S).1 = (Listing.ofOrder α).enumerate S ∧
      (ordered S).2 ≤ S.card * Nat.clog 2 S.card := by
  have h := run_spec (fun a b : α => decide (a ≤ b)) S.toList
  rw [← Multiset.coe_sort S.toList (· ≤ ·), Finset.coe_toList, Finset.length_toList] at h
  exact h

def finite {α : Type*} [LinearOrder α] (S : Finset α) : Job :=
  ⟨S.card,(ordered S).2,(ordered_spec S).2⟩

def keys (F : Finset Key) : Job :=
  @finite Key (LinearOrder.lift' Listing.keyTuple Listing.keyTuple_injective) F

def points (S : Finset Plane) : Job :=
  @finite Plane (LinearOrder.lift' Listing.pointTuple Listing.pointTuple_injective) S

def records {α : Type} [Wall.Rank α] (S : Finset α) : Job :=
  @finite ↥S (Wall.recordOrder S) S.attach

@[simp] theorem keys_size (F : Finset Key) : (keys F).size = F.card := rfl
@[simp] theorem points_size (S : Finset Plane) : (points S).size = S.card := rfl
@[simp] theorem records_size {α : Type} [Wall.Rank α] (S : Finset α) :
    (records S).size = S.card := S.card_attach

def events (F : Finset Key) (e : Edge) : Job :=
  job (fun a b => decide (a.1 ≤ b.1)) (Sweep.emitted F e.contacts)

theorem event_spec (F : Finset Key) (e : Edge) :
    let m := run (fun a b => decide (a.1 ≤ b.1)) (Sweep.emitted F e.contacts)
    m.2 = (events F e).calls ∧ Sweep.coalesce m.1 = Sweep.sortedGroups F e.contacts ∧
      (events F e).size ≤ 2 * F.card := by
  dsimp only
  rw [(run_spec _ _).1, Sweep.sortedGroups_eq_coalesce]
  refine ⟨rfl,?_,(Sweep.group_charge e F).2.1⟩
  congr 1
  exact Subsingleton.elim _ _

def edge (F : Finset Key) : Feature → Job
  | .vertex _ => ⟨0,0,by simp⟩
  | .edge e => events F e

theorem edge_size (F : Finset Key) (f : Feature) : (edge F f).size ≤ 2 * F.card := by
  cases f with
  | vertex => exact Nat.zero_le _
  | edge e => exact (event_spec F e).2.2

/-- Reserve the input and the inactive half while sorting the other
half. At merge time reserve four full lists (including the old input
and output) and one stack slot per item, plus the current frame. -/
def buffers (n : ℕ) : ℕ :=
  if n ≤ 1 then 2*n+1 else
    let a := (n+1)/2
    let b := n/2
    max (5*n+1) (max (n+b+1+buffers a) (n+a+1+buffers b))
termination_by n
decreasing_by all_goals omega

theorem buffers_le (n : ℕ) : buffers n ≤ 6*n+1 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [buffers]
    split
    · omega
    have := ih ((n+1)/2) (by omega)
    have := ih (n/2) (by omega)
    dsimp only
    omega

def slots (L : List Job) : ℕ := (L.map fun j => j.size+1).sum
def comparisons (L : List Job) : ℕ := (L.map Job.calls).sum
def scratch (L : List Job) : ℕ := (L.map fun j => buffers j.size).sum

@[simp] theorem slots_append (L R : List Job) : slots (L++R) = slots L + slots R := by
  simp [slots]

@[simp] theorem slots_cons (j : Job) (L : List Job) : slots (j::L) = j.size+1+slots L := rfl

theorem scratch_le (L : List Job) : scratch L ≤ 6 * slots L := by
  induction L with
  | nil => simp [scratch]
  | cons j L ih =>
    change buffers j.size + scratch L ≤ _
    rw [slots_cons]
    have := buffers_le j.size
    omega

theorem comparisons_le (L : List Job) : comparisons L ≤ slots L * Nat.clog 2 (slots L) := by
  induction L with
  | nil => simp [comparisons]
  | cons j L ih =>
    change j.calls + comparisons L ≤ _
    rw [slots_cons,add_mul]
    exact Nat.add_le_add (j.bound.trans (Nat.mul_le_mul (by omega)
      (Nat.clog_mono_right 2 (by omega)))) (ih.trans (Nat.mul_le_mul_left _
        (Nat.clog_mono_right 2 (by omega))))

open Reduce

theorem local_bound (L : List Job) (B k : ℕ) (h : slots L ≤ B * (k+1)) :
    (comparisons L : ℝ) ≤
      (B * (2 * (1 + Real.log ((B : ℝ)+1)))) * ((k : ℝ)+1) * logs k := by
  have hh : (Nat.clog 2 (slots L) : ℝ) ≤ 2 * logs B * logs k := by
    obtain h0 | h0 := Nat.eq_zero_or_pos (slots L)
    · rw [h0,Nat.clog_zero_right,Nat.cast_zero]
      have := zero_le_one.trans (logs_one B)
      have := zero_le_one.trans (logs_one k)
      positivity
    have hr : (slots L : ℝ) + 1 ≤ ((B : ℝ)+1) * ((k : ℝ)+1) := by
      have h' : (slots L : ℝ) ≤ (B : ℝ) * ((k : ℝ)+1) := by exact_mod_cast h
      nlinarith [Nat.cast_nonneg (α := ℝ) k]
    have hl := Real.log_le_log (by positivity) hr
    rw [Real.log_mul (by positivity) (by positivity)] at hl
    unfold logs
    nlinarith [height_le _ h0, mul_nonneg
      (Real.log_nonneg (show (1 : ℝ) ≤ B+1 by simp))
      (Real.log_nonneg (show (1 : ℝ) ≤ k+1 by simp))]
  have hs : (slots L : ℝ) ≤ B * ((k : ℝ)+1) := by exact_mod_cast h
  have hc : (comparisons L : ℝ) ≤ (slots L : ℝ) * Nat.clog 2 (slots L) := by
    exact_mod_cast comparisons_le L
  refine hc.trans ((mul_le_mul hs hh (by positivity) (by positivity)).trans_eq ?_)
  unfold logs
  ring

end
end Lumii.PlaneCut.Sort
