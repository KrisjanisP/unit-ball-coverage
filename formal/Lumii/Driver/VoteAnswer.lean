import Lumii.Driver.Registration

/-! Recover the full unit-ball answer from a translation alone. Count
and report on the original rows after repairing any crossed tie. -/

open Lumii.PlaneCut.Ram Lumii.PlaneCut.Ram.Scan Lumii.Reduction Lumii.SphereChart

namespace Lumii.Driver
noncomputable section
open scoped Classical

/-- Keep the supplied centre and report every covered input label in order. -/
theorem report_location {X : Type} {n : X → ℕ} {D : ℕ}
    (p : (x : X) → Fin (n x) → Vec D) (z : X → Vec D) :
    Flow 1 n (layout z (tape (order n) p))
      (fun x s =>
        let L := covered (p x) (z x)
        ⟨words (z x, (L.length : ℝ)) ++ s, L.map (fun i => (i.val:ℝ)), [], []⟩) := by
  let view := fun r : Σ x, Fin (n x) => (z r.1, p r.1 r.2)
  have i := Circuit.refl view
  have hit := (i.fst.dist i.snd).le (Circuit.one view)
  let count (x : X) := ((covered (p x) (z x)).length : ℝ)
  have hc : Computes 1 z (tape (order n) p) count :=
    (total (b := p) (order n) (order_all n)
      (fun x j => if dist (z x) (p x j) ≤ 1 then 1 else 0)
      (hit.cond (Circuit.one view) (Circuit.zero view))).congr
      (fun x => weight_one (p x) (z x))
  let head (x : X) := (z x, count x)
  have j := Circuit.refl (fun r : Σ x, Fin (n x) => (head r.1, p r.1 r.2))
  exact Flow.seq (Flow.congr hc.keep (by simp [len, order]) (fun _ _ => rfl) (fun _ _ => rfl))
    (labels head p (fun x k => decide (dist (z x) (p x k) ≤ 1))
      ((j.fst.fst.pair j.snd).check hit).decide)

namespace Consensus

theorem repair_answer :
    ∃ (A : Part) (C : ℕ), ∀ (n : ℕ) (v : Fin n → Space) (t : Space),
      let x := repair v t
      A.Runs (start t v) (finish x ((covered v x).length:ℝ) (covered v x))
        (C*(n+1)) (C*(n+1)) := by
  let X := Σ n : ℕ, (Fin n → Space) × Space
  let m (x : X) := x.1
  let v (x : X) : Fin (m x) → Space := x.2.1
  let t (x : X) := x.2.2
  have h := repair_compute v t
  obtain ⟨A,C,hA⟩ := Flow.seq
    (Flow.congr h (by simp [len, order]) (fun _ _ => rfl) (fun _ _ => rfl))
    (report_location v (fun x => repair (v x) (t x)))
  refine ⟨A,C,fun n p y => ?_⟩
  simpa only [layout,frame,start,finish,order,tape,m,v,t,words_prod,words_vec,words_real,
    List.length_map,List.length_finRange,List.append_nil,List.length_nil,Nat.add_zero,pow_one]
    using hA ⟨n,p,y⟩ []

/-- One call to either translation-only solver suffices, even for empty
input, repeated votes and ties. -/
theorem vote_answer :
    ∃ (E A : Part) (C : ℕ), 0 < C ∧
      ∀ (P : Machine) (T S : ℕ → ℕ), RegistrationLocation P T S →
        ∀ (n : ℕ) (v : Fin n → Space), (∀ i j, ∃ t : ℚ, v i j = (t:ℝ)) →
          ∃ x, (∀ y, (covered v y).length ≤ (covered v x).length) ∧
            RunsOn (close ((E.seq (call P)).seq A)) (start () v)
              (finish x ((covered v x).length:ℝ) (covered v x))
              (T n+C*(n+1)) (S n+C*(n+1)) := by
  obtain ⟨E,R,c,hc,hlink⟩ := vote_link
  obtain ⟨A,d,hA⟩ := repair_answer
  refine ⟨E,R.seq A,c+d,by omega,fun P T S hp n v hr => ?_⟩
  obtain ⟨t,opt,run⟩ := encoded_location hp v hr
  have r := (hlink n v t P (T n) (S n) run).join (hA n v t)
  rw [seq_assoc] at r
  exact ⟨_,opt,close_run (r.mono (by rw [Nat.add_mul]; omega) (by rw [Nat.add_mul]; omega))⟩

end Consensus
end
end Lumii.Driver
