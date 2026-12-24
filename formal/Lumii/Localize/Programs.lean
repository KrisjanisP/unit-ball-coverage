import Lumii.Localize.Root
import Lumii.Driver.Build.ROM

/-!
Use the ordinary input formats and label pass. Neither the number of
coverable sets nor a bound on the optimum is an input to the program.
-/

open Lumii.Driver Lumii.Driver.Build Lumii.PlaneCut.Ram Lumii.ScoreBound
namespace Lumii.Localize

variable {B : Type} [Pack B]

def programUsing (M : Scan.Machine) (d : ℕ) (u : Net (Unit × B) (BallRow (d+2))) :
    Scan.Machine :=
  close (u.prepare.seq ((rootCode M d).seq (reportCode (d+2))))

set_option compiler.extract_closed false in
@[noinline, nospecialize] def generate (d : ℕ) (u : Net (Unit × B) (BallRow (d+2))) :
    Scan.Machine :=
  programUsing (Fast.generate ()) d u

theorem generate_spec {X : Type} {n : X → ℕ} (d : ℕ) (u : Net (Unit × B) (BallRow (d+2)))
    (b : (x : X) → Fin (n x) → B) (p : (x : X) → Fin (n x) → Point (d+2))
    (w : (x : X) → Fin (n x) → ℝ) (hw : ∀ x i, 0 ≤ w x i)
    (hc : u.Rep (fun t : Σ x, Fin (n x) => ((),b t.1 t.2))
      (fun t => input (p t.1) (w t.1) t.2)) :
    ∃ C : ℕ, 0 < C ∧ ∀ x,
      let z := result d (p x) (w x) (List.finRange (n x))
      RunsOn (generate d u) (start () (b x)) (finish z.1 z.2 (covered (p x) z.1))
        (C * (sorting (n x) + count (p x))) (C * (n x+1)) := by
  have he : generate d u = programUsing Fast.solver d u :=
    congrArg (fun M => programUsing M d u) Fast.generate_eq
  rw [he]
  let z x := result d (p x) (w x) (List.finRange (n x))
  obtain ⟨H,h⟩ := Build.prepare (a := blank X) (b := b) (c := fun x => input (p x) (w x)) hc
  obtain ⟨K,hk⟩ := root_run d
  obtain ⟨M,hm⟩ := Build.report p (fun _ _ => 1) (fun _ _ => true) w z
  refine ⟨H+K+M+1,Nat.succ_pos _,fun x => ?_⟩
  have pre := h x []
  have main := hk (p x) (w x) (hw x) []
  have last := hm x []
  have full := close_run (pre.join (main.join last))
  have hi : layout (blank X) (tape (order n) b) x [] = start () (b x) := by
    simp [blank,layout,tape,order,frame,start]
  have ho : words (z x) ++ [] = List.ofFn (z x).1.ofLp ++ [(z x).2] := by
    rw [List.append_nil,← words_vec,← words_real,← words_prod]
  have hf : (List.finRange (n x)).filter (hits (p x) (fun _ => 1) (fun _ => true) (z x).1) =
      covered (p x) (z x).1 := by
    unfold Driver.hits covered
    congr 1
  simp only [hi, ho, indices, hf, pow_one, List.length_nil, Nat.add_zero] at full
  refine full.mono ?_ ?_
  · have hs := (sorting_linear (n x)).trans (Nat.le_add_right _ (count (p x)))
    have h₁ := Nat.mul_le_mul_left H hs
    have h₂ := Nat.mul_le_mul_left M hs
    simp only [Nat.add_mul, Nat.one_mul]
    omega
  · simp only [Nat.add_mul, Nat.one_mul]
    omega

def weightedProgram (d : ℕ) : Scan.Machine := generate d (weightedNet d)

def unitProgram (d : ℕ) : Scan.Machine := generate d (unitNet d)

private structure Weighted (D : ℕ) where
  n : ℕ
  p : Fin n → Point D
  w : Fin n → ℝ
  hw : ∀ i, 0 ≤ w i

theorem weighted_run (d : ℕ) :
    ∃ C : ℕ, 0 < C ∧ ∀ (n : ℕ) (p : Fin n → Point (d+2)) (w : Fin n → ℝ), (∀ i, 0 ≤ w i) →
      let z := result d p w (List.finRange n)
      z.2 = weight p w z.1 ∧ (∀ y, weight p w y ≤ z.2) ∧
        RunsOn (weightedProgram d) (start () (fun i => (p i,w i))) (finish z.1 z.2 (covered p z.1))
          (C * (sorting n + count p)) (C * (n+1)) := by
  let X := Weighted (d+2)
  let b (x : X) (i : Fin x.n) := (x.p i,x.w i)
  let view := fun t : Σ x : X, Fin x.n => ((),b t.1 t.2)
  have i := (Net.Rep.refl view).snd
  obtain ⟨C,hC,h⟩ := generate_spec (n := fun x : X => x.n) d (weightedNet d) b (fun x => x.p)
    (fun x => x.w) (fun x => x.hw)
    (i.fst.pair ((Net.Rep.one view).pair ((Net.Rep.bool view true).pair i.snd)))
  refine ⟨C,hC,fun n p w hw => ?_⟩
  obtain ⟨he,hopt⟩ := result_weight d p w hw
  exact ⟨he,hopt,h ⟨n,p,w,hw⟩⟩

theorem unit_run (d : ℕ) :
    ∃ C : ℕ, 0 < C ∧ ∀ (n : ℕ) (p : Fin n → Point (d+2)),
      let z := result d p (fun _ => 1) (List.finRange n)
      z.2 = ((covered p z.1).length : ℝ) ∧ (∀ y, ((covered p y).length : ℝ) ≤ z.2) ∧
        RunsOn (unitProgram d) (start () p) (finish z.1 z.2 (covered p z.1))
          (C * (sorting n + count p)) (C * (n+1)) := by
  let X := Σ n : ℕ, Fin n → Point (d+2)
  let view := fun t : Σ x : X, Fin x.1 => ((),t.1.2 t.2)
  have i := (Net.Rep.refl view).snd
  obtain ⟨C,hC,h⟩ := generate_spec (n := fun x : X => x.1) d (unitNet d) (fun x => x.2)
    (fun x => x.2) (fun _ _ => 1) (fun _ _ => zero_le_one)
    (i.pair ((Net.Rep.one view).pair ((Net.Rep.bool view true).pair (Net.Rep.one view))))
  refine ⟨C,hC,fun n p => ?_⟩
  have hs := result_weight d p (fun _ => 1) (fun _ => zero_le_one)
  simp only [weight_one] at hs
  exact ⟨hs.1,hs.2,h ⟨n,p⟩⟩

end Lumii.Localize
