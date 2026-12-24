import Lumii.Driver.Threshold

/-!
Fixed-dimensional reduction on the same instruction set. A placement
program may return only the optimum value, or a point and labels too.
One saved length word and two fixed-size header computations suffice to
recover the incidence count and the affine-degeneracy decision.
-/

open Lumii.PlaneCut.Ram.Scan Lumii.PlaneCut.Ram.Rewrite Lumii.Reduction

namespace Lumii.Driver
noncomputable section

variable {D n : ℕ}

def incidenceOutput (p : Fin n → Fin D → ℤ) (L : List ℝ) (b : Bool) : Stacks :=
  ⟨words ((Lens.incidence p:ℝ),b),L,[],[]⟩

def decision (p : Fin n → Fin D → ℤ) (b : Bool) : Prop :=
  b = true ↔ ∃ J, Lens.coplanar p J ∧ J.card = D+1

theorem reduction_pipeline (hd : 2 ≤ D) (X : Type) [Pack X] (P : Machine) :
    ∃ (M : Machine) (C : ℕ), 0 < C ∧
      ∀ (n : ℕ) (p : Fin n → Fin D → ℤ), Function.Injective p →
        let q := encoded hd p
        Function.Injective q ∧ (∀ i j, ∃ t : ℚ, q i j = (t:ℝ)) ∧
        ∀ (x : Vec D) (a : X) (L : List ℝ) (t s : ℕ),
          (∀ y, (covered q y).length ≤ (covered q x).length) →
          RunsOn P (start () q) ⟨words (a,((covered q x).length:ℝ)),L,[],[]⟩ t s →
          ∃ b : Bool, decision p b ∧
            RunsOn M (start () (points p)) (incidenceOutput p L b)
              (t+C*(n+1)) (s+C*(n+1)) := by
  obtain ⟨E,k,hk,hE⟩ := linear_reduction hd
  obtain ⟨Q,hQ⟩ := compose E P
  obtain ⟨M,d,hM⟩ := threshold D X Q
  refine ⟨M,k+d+62,by omega,fun n p hin => ?_⟩
  let q := encoded hd p
  obtain ⟨enc,inj,rat,⟨z,hz⟩,hub,iff⟩ := hE n p hin
  refine ⟨inj,rat,fun x a L t s opt run => ?_⟩
  have val : (covered q x).length = n + Lens.incidence p :=
    le_antisymm (hub x) (hz ▸ opt z)
  let b := decide (D+1 ≤ Lens.incidence p)
  refine ⟨b,?_,?_⟩
  · rw [decision,iff]
    simp only [b,decide_eq_true_eq]
    constructor
    · intro h
      exact ⟨x,(Nat.add_le_add_left h n).trans val.ge⟩
    · rintro ⟨y,hy⟩
      exact Nat.le_of_add_le_add_left (hy.trans (hub y))
  · have h := hQ enc run
    have hr := hM n ((covered q x).length:ℝ) a
      (start () (points p)).left L _ _ h
    have he : excess D n ((covered q x).length:ℝ) = ((Lens.incidence p:ℝ),b) := by
      simp [excess,val,b]
      exact_mod_cast Nat.succ_le_iff
    rw [he] at hr
    refine hr.mono ?_ ?_ <;> simp only [Nat.add_mul,Nat.mul_add,Nat.mul_one] <;> omega

def CountSolver (D : ℕ) (P : Machine) (T S : ℕ → ℕ) : Prop :=
  ∀ (n : ℕ) (p : Fin n → Vec D), Function.Injective p →
    (∀ i j, ∃ t : ℚ, p i j = (t:ℝ)) →
    ∃ x : Vec D, (∀ y, (covered p y).length ≤ (covered p x).length) ∧
      RunsOn P (start () p) ⟨[((covered p x).length:ℝ)],[],[],[]⟩ (T n) (S n)

/-- No label list, optimal point or geometric certificate is required of the
count oracle. The output is two real words, with the flag coded as 0 or 1. -/
theorem count_transfer (hd : 2 ≤ D) {P : Machine} {T S : ℕ → ℕ}
    (hp : CountSolver D P T S) :
    ∃ (M : Machine) (C : ℕ), 0 < C ∧
      ∀ (n : ℕ) (p : Fin n → Fin D → ℤ), Function.Injective p →
        ∃ b : Bool, decision p b ∧ RunsOn M (start () (points p)) (incidenceOutput p [] b)
          (T (n*2)+C*(n+1)) (S (n*2)+C*(n+1)) := by
  obtain ⟨M,C,hC,h⟩ := reduction_pipeline hd Unit P
  refine ⟨M,C,hC,fun n p hin => ?_⟩
  obtain ⟨inj,rat,use⟩ := h n p hin
  obtain ⟨x,opt,run⟩ := hp (n*2) _ inj rat
  exact use x () [] _ _ opt (by simpa only [words_prod,words_unit,List.nil_append,words_real]
    using run)

end
end Lumii.Driver
