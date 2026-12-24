import Lumii.PlaneCut.Reduce.Picker
import Lumii.PlaneCut.Reduce.Profile

/-!
Use the final list table for selection. Count two potential evaluations
per comparison, including the comparison of the initial key with itself.
The reserve allows full membership scans and slot counts in each mass,
both copies of the pair rate, and the unshortened prefix in every trial.
-/

namespace Lumii.PlaneCut.Reduce
noncomputable section
open scoped Classical

namespace Table

/-- Select on the same ordered pool as `Sample.pick`. -/
def bestKey (P : Finset Key) (hp : P.Nonempty) (V : Key → ℝ) : Key × ℕ :=
  let L := Listing.enumerate P
  L.foldl (fun (r : Key × ℕ) k =>
    (if V k < V r.1 then k else r.1,r.2+2)) (L.head (Listing.ne_nil hp),0)

theorem bestKey_spec (P : Finset Key) (hp : P.Nonempty) (V : Key → ℝ) :
    bestKey P hp V = (Sample.pick P hp V,2*P.card) := by
  have aux (L : List Key) (x : Key) (s : ℕ) :
      L.foldl (fun (r : Key × ℕ) k => (if V k < V r.1 then k else r.1,r.2+2)) (x,s) =
        (L.foldl (fun r k => if V k < V r then k else r) x, s+2*L.length) := by
    induction L generalizing x s with
    | nil => simp
    | cons k L ih =>
      simp only [List.foldl_cons,ih,List.length_cons]
      congr 1
      omega
  simp only [bestKey,aux,Listing.length,zero_add,Sample.pick]

def draws (P : Finset Key) (hp : P.Nonempty) (V : ℕ → List Key → ℝ) :
    ℕ → List Key → List Key × ℕ
  | 0, A => (A,0)
  | n+1, A =>
    let b := bestKey P hp fun k => V n (k::A)
    let r := draws P hp V n (b.1 :: A)
    (r.1,b.2+r.2)

theorem draws_spec (P : Finset Key) (hp : P.Nonempty) (V : ℕ → List Key → ℝ)
    (t : ℕ) (A : List Key) :
    draws P hp V t A = (Sample.greedy P hp V t A,t*(2*P.card)) := by
  induction t generalizing A with
  | zero => simp [draws,Sample.greedy]
  | succ t ih =>
    simp only [draws,bestKey_spec,ih,Sample.greedy,Nat.succ_mul t,Nat.add_comm]

/-- `s` slots, `t` draws and a row of length `m`. Count one full
membership and weight scan per pool key, plus the miss test on the
prefix and up to `t` multiplications for the power. -/
def rowCost (s t m : ℕ) := s*(m+1+s+4) + t*(m+1) + t+8

/-- Pay for prefix pairs, prefix against pool and two pool squares,
including a slot scan for each weight. Reserve also a fresh pool build. -/
def pairCost (s t : ℕ) := (t*t + t*s + 2*s*(s+1) + (s+1)^2) * (s+8) + 32

/-- Include the traversal of the row lengths for the meter itself,
even when the caller requests zero draws. -/
def charge (s t evals : ℕ) (X : List (List Key)) :=
  (s+t+1)^2 + t*(s+1)^2 + (evals+1) * (pairCost s t + (X.map fun x => rowCost s t x.length).sum)

def cap (u t rows : ℕ) :=
  (u+t+1)^2 + t*(u+1)^2 + (t*(2*u)+1)*(pairCost u t + rows*rowCost u t u)

def select (c : Trapezoid) (ρ j : ℕ) (L : List Key) (X : List (List Key)) : Finset Key × ℕ :=
  let t := 4*ρ*j
  if h : L.toFinset.Nonempty then
    let r := draws L.toFinset h (rowsPotential c ρ t L X) t []
    (r.1.toFinset,charge L.length t r.2 X)
  else (∅,1)

theorem select_eq (c : Trapezoid) (ρ j : ℕ) (L : List Key) (X : List (List Key))
    (hn : (supports X).Nodup) :
    (select c ρ j L X).1 = c.choose ⟨L.toFinset,weight L,(supports X).toFinset⟩ ρ j := by
  rw [← pickRows_eq _ _ _ _ _ hn]
  unfold select pickRows
  split <;> simp only [draws_spec]

theorem select_le (c : Trapezoid) (ρ j : ℕ) (L : List Key) (X : List (List Key))
    {u r : ℕ} (hs : L.length ≤ u) (hr : X.length ≤ r)
    (hw : ∀ x ∈ X, x.length ≤ L.length) :
    (select c ρ j L X).2 ≤ cap u (4*ρ*j) r := by
  let t := 4*ρ*j
  have hb : (X.map fun x => rowCost L.length t x.length).sum ≤ r * rowCost u t u := by
    have h := List.sum_le_sum (l := X) (f := fun x => rowCost L.length t x.length)
      (g := fun _ => rowCost u t u) (by
        intro x hx
        have := (hw x hx).trans hs
        unfold rowCost
        gcongr)
    rw [List.map_const', List.sum_replicate,smul_eq_mul] at h
    exact h.trans (Nat.mul_le_mul_right _ hr)
  have hp := (List.toFinset_card_le L).trans hs
  simp only [select,draws_spec]
  split
  · unfold charge cap
    have h : pairCost L.length t ≤ pairCost u t := by unfold pairCost; gcongr
    change (L.length+t+1)^2 + t*(L.length+1)^2 +
      (t*(2*L.toFinset.card)+1)*(pairCost L.length t + _) ≤ _
    gcongr
  · unfold cap
    have h : 1 ≤ (u+4*ρ*j+1)^2 := one_le_pow₀ (by omega)
    exact h.trans (by omega)

end Table

namespace Machine
variable {C : Catalogue Key} (M : Machine C) (p : Parameters C)

private theorem table_correct {K : Type} [DecidableEq K] {A : Catalogue K}
    {N : Machine A} {L : List K} (h : Trace.Patterns.Correct N L) :
    (Table.supports (N.finish L).1).toFinset = A.masks L ∧
      (Table.supports (N.finish L).1).Nodup ∧
      ∀ x ∈ (N.finish L).1, x.length ≤ L.length := by
  have he (a b : DecidableEq K) : @Table.supports K a = @Table.supports K b := by
    rw [Subsingleton.elim a b]
  obtain ⟨eq,hn,hw,_⟩ := h
  rw [he _ (inferInstance : DecidableEq K)] at eq hn
  exact ⟨eq,hn,hw⟩

def chooseRows (c : Trapezoid) (F : Finset Key) : Finset Key × ℕ :=
  let r := M.run p.ρ F
  Table.select c p.ρ p.j r.kept r.rows

def pickCap := Table.cap (2 ^ C.rootExp p.ρ) (4*p.ρ*p.j) (C.envelope * p.ρ^(4*C.h))

theorem chooseRows_spec (hd : ∀ L, Trace.Patterns.Correct M L)
    (c : Trapezoid) (F : Finset Key) (hf : F.Nonempty) :
    (M.chooseRows p c F).1 = c.choose (p.sketch F) p.ρ p.j ∧
      (M.chooseRows p c F).2 ≤ pickCap p := by
  let r := M.run p.ρ F
  have hrow : r.rows = (M.finish r.kept).1 := rfl
  have h : (Table.supports r.rows).Nodup ∧ ∀ x ∈ r.rows, x.length ≤ r.kept.length := by
    rw [hrow]
    exact (table_correct (hd r.kept)).2
  have hr : 0 < p.ρ := lt_of_lt_of_le (by decide : 0 < 2) p.ratio
  have he : r.kept = C.compress p.ρ F := (M.run_spec p.ρ F hf).1
  have hs : r.kept.length ≤ 2 ^ C.rootExp p.ρ := by
    rw [he]
    exact (C.compress_spec _ hr _ hf).2.2.1
  have hm : r.rows.length ≤ C.envelope*p.ρ^(4*C.h) := by
    have hc : (Table.supports r.rows).toFinset = C.masks r.kept := by
      rw [hrow]
      exact (table_correct (hd r.kept)).1
    have hh := C.mask_bound hr hs
    rw [← hc,List.toFinset_card_of_nodup h.1,Table.supports,List.length_map] at hh
    exact hh
  refine ⟨?_,Table.select_le _ _ _ _ _ hs hm h.2⟩
  rw [← M.sketch_eq p F]
  exact Table.select_eq _ _ _ _ _ h.1

end Machine
end
end Lumii.PlaneCut.Reduce
