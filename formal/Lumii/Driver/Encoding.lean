import Lumii.Driver.Height
import Lumii.Driver.SiteCircuit
import Lumii.Driver.PairOrder
import Lumii.Driver.Unit

/-!
The reduction takes only the integer coordinates, stored in real words.
The output uses the exact input layout of the unit-ball program, with
the two rational sites of each pair in consecutive positions.
-/

open Lumii.PlaneCut.Ram.Scan Lumii.Reduction

namespace Lumii.Driver
noncomputable section

variable {D n : ℕ} (hd : 2 ≤ D)

def points (p : Fin n → Fin D → ℤ) := fun i => Lens.vec (p i)

def encoded (hd : 2 ≤ D) (p : Fin n → Fin D → ℤ) : Fin (n*2) → Vec D :=
  fun i => Lens.targets hd (Lens.height p) p (pairIndex n i)

private theorem pair_flow {X : Type} {m : X → ℕ} (p : (x : X) → Fin (m x) → Fin D → ℤ) :
    Flow 1 m (layout (blank X) (tape (order m) (fun x => points (p x))))
      (layout (blank X) (tape (order (fun x => m x * 2)) (fun x => encoded hd (p x)))) := by
  let U x := Lens.height (p x)
  let u x := (U x : ℝ)
  let input x := points (p x)
  let q x := Lens.targets hd (U x) (p x)
  let pair x i := (q x (i,false),q x (i,true))
  have first : Computes 1 (blank X) (tape (order m) input) u :=
    computeHeight (order m) (order_all m) p
  let arg := fun t : Σ x, Fin (m x) => (U t.1,p t.1 t.2)
  have make := prepare (a := u) (b := input) (c := pair)
    (((Circuit.lensSite hd false).pull arg).pair ((Circuit.lensSite hd true).pull arg))
  have i := Circuit.refl (fun x => (m x:ℝ))
  have count := header (i.add i) (tape (order m) pair) 1
  refine Flow.seq (u := layout (blank X) (tape (order m) input))
    (Flow.congr first (by simp [len,order]) (fun _ _ => rfl) (fun _ _ => rfl))
    (make.seq (count.congr (by simp [len,order]) ?_ ?_))
  · intro x s
    simp [layout,frame,blank,order]
  · intro x s
    have he := pair_rows (q x)
    simp only [layout,frame,blank,tape,order,List.length_map,List.length_finRange,
      words_real,words_unit,List.cons_append,List.nil_append,Nat.cast_add,mul_two]
    exact congrArg (fun l => PlaneCut.Ram.Rewrite.Quad.mk
      (((m x:ℝ) + m x) :: s) l [] []) he

theorem encoding_machine :
    ∃ (M : Machine) (C : ℕ), 0 < C ∧ ∀ (n : ℕ) (p : Fin n → Fin D → ℤ),
      RunsOn M (start () (points p)) (start () (encoded hd p)) (C * (n+1)) (C * (n+1)) := by
  let X := Σ n : ℕ, Fin n → Fin D → ℤ
  obtain ⟨M,C,hC,h⟩ :=
    (pair_flow hd (m := fun x : X => x.1) (fun x => x.2)).machine
  refine ⟨M,C,hC,fun n p => ?_⟩
  simpa only [layout,frame,start,blank,order,tape,List.length_map,List.length_finRange,
    List.append_nil,pow_one] using h ⟨n,p⟩

theorem encoded_count (p : Fin n → Fin D → ℤ) (y : Vec D) :
    (covered (encoded hd p) y).length = Lens.hits (Lens.targets hd (Lens.height p) p) y := by
  rw [← List.toFinset_card_of_nodup (covered_nodup _ _),Lens.hits]
  apply Finset.card_equiv (pairIndex n)
  intro i
  simp [mem_covered,encoded]

/-- Every input length uses the same machine. Its output tape is an input
of twice that length for `unit_ball_machine`, with the exact incidence threshold. -/
theorem linear_reduction :
    ∃ (M : Machine) (C : ℕ), 0 < C ∧ ∀ (n : ℕ) (p : Fin n → Fin D → ℤ),
      Function.Injective p →
      let q := encoded hd p
      RunsOn M (start () (points p)) (start () q) (C * (n+1)) (C * (n+1)) ∧
      Function.Injective q ∧ (∀ i j, ∃ t : ℚ, q i j = (t:ℝ)) ∧
      (∃ x, (covered q x).length = n + Lens.incidence p) ∧
      (∀ y, (covered q y).length ≤ n + Lens.incidence p) ∧
      ((∃ J, Lens.coplanar p J ∧ J.card = D+1) ↔
        ∃ y, n + (D+1) ≤ (covered q y).length) := by
  obtain ⟨M,C,hC,h⟩ := encoding_machine hd
  refine ⟨M,C,hC,fun n p hin => ?_⟩
  obtain ⟨_,hinj,hl,hu,_⟩ := Lens.rational_encoding hd p hin
  refine ⟨h n p,hinj.comp (pairIndex n).injective,fun i j => ⟨_,rfl⟩,?_,?_,?_⟩
  · simpa only [encoded_count,Fintype.card_fin] using hl
  · simpa only [encoded_count,Fintype.card_fin] using hu
  · simpa only [encoded_count,Fintype.card_fin] using Lens.degeneracy_iff hd p hin

end
end Lumii.Driver
