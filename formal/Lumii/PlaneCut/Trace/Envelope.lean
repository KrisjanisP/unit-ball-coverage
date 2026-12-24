import Lumii.PlaneCut.Trace.Recipe

/-! Polynomial majorants for every intermediate list, including pivot squares. -/

namespace Lumii.PlaneCut.Trace
noncomputable section

structure Envelope where
  A : ℕ
  d : ℕ

namespace Envelope

def atSize (e : Envelope) (n : ℕ) := e.A * (1+n)^e.d
def adjust (e : Envelope) : Envelope := ⟨e.A,2*e.d⟩

instance : Add Envelope := ⟨fun a b => ⟨a.A+b.A,max a.d b.d⟩⟩
instance : Mul Envelope := ⟨fun a b => ⟨a.A*b.A,a.d+b.d⟩⟩
instance (n : ℕ) : OfNat Envelope n := ⟨⟨n,0⟩⟩

def input : Envelope := ⟨1,1⟩
def constant (n : ℕ) : Envelope := ⟨n,0⟩

theorem plus {u v n : ℕ} {a b : Envelope} (h : u ≤ a.atSize n) (k : v ≤ b.atSize n) :
    u + v ≤ (a+b).atSize n := by
  refine (Nat.add_le_add h k).trans ?_
  change _ ≤ (a.A+b.A)*(1+n)^(max a.d b.d)
  rw [add_mul]
  unfold atSize
  exact Nat.add_le_add
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (le_max_left _ _)))
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (le_max_right _ _)))

theorem times {u v n : ℕ} {a b : Envelope} (h : u ≤ a.atSize n) (k : v ≤ b.atSize n) :
    u * v ≤ (a*b).atSize n := by
  refine (Nat.mul_le_mul h k).trans_eq ?_
  change a.A * (1+n)^a.d * (b.A * (1+n)^b.d) = a.A*b.A*(1+n)^(a.d+b.d)
  rw [pow_add,mul_mul_mul_comm]

theorem fixed (x n : ℕ) : x ≤ (constant x).atSize n := by simp [atSize,constant]
theorem unit (n : ℕ) : 1 ≤ (1 : Envelope).atSize n := fixed 1 n
theorem var (n : ℕ) : n ≤ input.atSize n := by simp [atSize,input]
theorem var_one (n : ℕ) : 1+n ≤ input.atSize n := by simp [atSize,input]

theorem adjust_le (a : Envelope) (n : ℕ) : a.atSize (n*n) ≤ a.adjust.atSize n := by
  simp only [atSize,adjust,pow_mul]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by nlinarith) _)

def product (a b : Envelope) := (a+1)*(b+1)

theorem product_le {u v n : ℕ} {a b : Envelope} (h : u ≤ a.atSize n) (k : v ≤ b.atSize n) :
    Recipe.cross u v ≤ (product a b).atSize n :=
  times (plus h (unit n)) (plus k (unit n))

end Envelope

namespace Recipe
open Envelope
variable {K : Type} [Channels K] {m : Mode}

def budget : {K : Type} → [Channels K] → Recipe m K → Envelope
  | _, _, @Recipe.one _ _ _ _ => 2
  | _, _, @Recipe.wild _ _ _ => 3
  | _, _, @Recipe.neg _ _ _ a => a.budget + a.budget + 1
  | _, _, @Recipe.pair _ _ _ _ a b =>
    a.budget + b.budget + product a.budget b.budget + a.budget*b.budget + 1
  | _, _, @Recipe.pivot _ _ _ a =>
    let b := a.budget.adjust
    b + product input input + product input b + input*b + 2

theorem work_le (a : Recipe m K) (L : List K) : a.work L ≤ a.budget.atSize L.length := by
  induction a with
  | one g => exact fixed 2 _
  | wild => exact fixed 3 _
  | neg a ih =>
    exact plus (plus (ih L) ((a.size_work L).trans (ih L))) (unit _)
  | pair j a b ia ib =>
    have x := (a.size_work L).trans (ia L)
    have y := (b.size_work L).trans (ib L)
    exact plus (plus (plus (plus (ia L) (ib L)) (product_le x y)) (times x y)) (unit _)
  | pivot a ih =>
    have h := ih (L ×ˢ L)
    rw [List.length_product] at h
    have j := h.trans (adjust_le a.budget L.length)
    have x := (a.size_work _).trans j
    have y := var L.length
    exact plus (plus (plus (plus j (product_le y y)) (product_le y x)) (times y x)) (fixed 2 _)

end Recipe
end
end Lumii.PlaneCut.Trace
