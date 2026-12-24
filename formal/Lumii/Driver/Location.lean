import Lumii.Driver.Incidence

/-! Retain only the optimal centre, using the score to clear the label tape. -/

open Lumii.PlaneCut.Ram Lumii.PlaneCut.Ram.Scan Lumii.PlaneCut.Ram.Rewrite
open Lumii.Reduction

namespace Lumii.Driver
noncomputable section

def LocationSolver (D : ℕ) (P : Machine) (T S : ℕ → ℕ) : Prop :=
  ∀ (n : ℕ) (p : Fin n → Vec D), Function.Injective p →
    (∀ i j, ∃ t : ℚ, p i j = (t:ℝ)) →
    ∃ x : Vec D, (∀ y, (covered p y).length ≤ (covered p x).length) ∧
      RunsOn P (start () p) ⟨words x,[],[],[]⟩ (T n) (S n)

def dropLabel : Rule Unit :=
  ⟨1,1,0,0,.send () ⟨[.load 0],[],[],[]⟩⟩

theorem dropLabels_run (L s : List ℝ) :
    (Part.pass dropLabel).Runs ⟨(L.length:ℝ)::s,L,[],[]⟩ ⟨s,[],[],[]⟩
      ((Part.pass dropLabel).size*(L.length+1))
      (21+L.length+s.length+(Part.pass dropLabel).size) := by
  let f : ℝ → Stacks := fun a => ⟨[],[a],[],[]⟩
  let g : ℝ → Stacks := fun _ => ⟨[],[],[],[]⟩
  have h : Part.Moves dropLabel f g := ⟨by intros; rfl,
    by intros; exact ⟨rfl,rfl,rfl,rfl⟩,by intros; rfl⟩
  have hf : Quad.batch f L = ⟨[],L,[],[]⟩ := by simp [Quad.batch,f]
  have hg : Quad.batch g L.reverse = ⟨[],[],[],[]⟩ := by simp [Quad.batch,g]
  have hr := Part.pass_run h L ⟨s,[],[],[]⟩
  rw [hf,hg] at hr
  simpa [Part.counted,Quad.join,Quad.size] using hr

theorem keep_location (D : ℕ) :
    ∃ (A : Part) (C : ℕ), 0 < C ∧
      ∀ (P : Machine) {n : ℕ} (p : Fin n → Vec D) (x : Vec D) (t s : ℕ),
        RunsOn P (start () p) (finish x ((covered p x).length:ℝ) (covered p x)) t s →
        RunsOn (close ((call P).seq A)) (start () p) ⟨words x,[],[],[]⟩
          (t+C*(n+1)) (s+C*(n+1)) := by
  have i := Circuit.refl (fun u : Vec D × ℝ => (u,(),(),()))
  obtain ⟨q,hq⟩ := ports_run ((i.fst.snd.pair i.fst.fst).pair i.snd)
  refine ⟨q.seq (Part.pass dropLabel),q.size+(Part.pass dropLabel).size+D+32,
    by omega,?_⟩
  intro P n p x t s run
  let L := (covered p x).map (fun i => (i.val:ℝ))
  have first := run.relocate []
  have swap := hq (x,((covered p x).length:ℝ)) ⟨[],L,[],[]⟩
  have last := dropLabels_run L (words x)
  simp only [finish,ports,Quad.join,words_prod,words_unit,words_real,words_vec,
    List.append_nil,List.nil_append,List.cons_append,L,List.length_map,List.length_nil]
    at first swap last
  have hl : (covered p x).length ≤ n := by
    unfold covered
    exact (List.length_filter_le _ _).trans_eq List.length_finRange
  have ht := Nat.mul_le_mul_left (Part.pass dropLabel).size hl
  apply close_run
  refine (first.join (swap.join last)).mono ?_ ?_ <;>
    simp only [Quad.size,List.length_append,List.length_ofFn,List.length_cons,
      List.length_nil,List.length_map,Nat.add_mul,Nat.mul_add,Nat.mul_one] <;> omega

theorem location_adapter (D : ℕ) :
    ∃ (A : Part) (C : ℕ), 0 < C ∧ ∀ (P : Machine) (T S : ℕ → ℕ),
      RationalSolver D P T S → LocationSolver D (close ((call P).seq A))
        (fun n => T n+C*(n+1)) (fun n => S n+C*(n+1)) := by
  obtain ⟨A,C,hC,hA⟩ := keep_location D
  refine ⟨A,C,hC,fun P T S hp n p hin hrat => ?_⟩
  obtain ⟨x,opt,run⟩ := hp n p hin hrat
  exact ⟨x,opt,hA P p x (T n) (S n) run⟩

end
end Lumii.Driver
