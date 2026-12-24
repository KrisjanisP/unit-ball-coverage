import Lumii.Driver.Speedups

/-! Retain just the degeneracy bit of a hyperplane certificate. The
incidence count specifies how many original labels to erase. -/

open Lumii.Reduction Lumii.PlaneCut.Ram Lumii.PlaneCut.Ram.Scan Lumii.PlaneCut.Ram.Rewrite

namespace Lumii.Driver
noncomputable section

theorem plane_decision (D : ℕ) :
    ∃ (A : Part) (C : ℕ), 0 < C ∧ ∀ (P : Machine) (T S : ℕ → ℕ),
      HyperplaneSolver D P T S → DegeneracySolver D (close ((call P).seq A))
        (fun n => T n+C*(n+1)) (fun n => S n+C*(n+1)) := by
  have i := Circuit.refl (fun u : Vec D × ℝ × ℝ × Bool => (u,(),(),()))
  obtain ⟨q,hq⟩ := ports_run ((i.fst.snd.snd.fst.pair i.fst.snd.snd.snd).pair i.snd)
  refine ⟨q.seq (Part.pass dropLabel),q.size+(Part.pass dropLabel).size+D+32,
    by omega,?_⟩
  intro P T S hp n p hin
  obtain ⟨u,b,_,_,hb,run⟩ := hp n p hin
  let I := incident p u
  let L := indices (fun j => decide (j ∈ I))
  have hI : ((List.finRange n).filter (fun j => decide (j ∈ I))).toFinset = I := by
    ext j
    simp
  have hL : L.length = I.card := by
    simp only [L,indices,List.length_map]
    rw [← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _),hI]
  have hl : L.length ≤ n := by
    simpa only [L,indices,List.length_map,List.length_finRange] using
      List.length_filter_le (fun j => decide (j ∈ I)) (List.finRange n)
  have ht := Nat.mul_le_mul_left (Part.pass dropLabel).size (hL ▸ hl)
  have first := run.relocate []
  have project := hq (u.1,u.2,(I.card:ℝ),b) ⟨[],L,[],[]⟩
  have last := dropLabels_run L (words b)
  rw [hL] at last
  simp only [certificate,ports,Quad.join,words_prod,words_unit,words_real,words_vec,
    List.append_nil,List.nil_append,List.cons_append,List.length_nil] at first project
  refine ⟨b,hb,close_run ((first.join (project.join last)).mono ?_ ?_)⟩ <;>
    simp only [Quad.size,List.length_append,List.length_ofFn,List.length_cons,words_length,
      width_bool,List.length_nil,Nat.add_mul,Nat.mul_add,Nat.mul_one] <;> omega

theorem location_decision {D : ℕ} (hd : 2 ≤ D) :
    ∃ (E A B : Part) (C : ℕ), 0 < C ∧ ∀ (P : Machine) (T S : ℕ → ℕ),
      LocationSolver D P T S →
      DegeneracySolver D (close ((call (close ((E.seq (call P)).seq A))).seq B))
        (fun n => T (n*2)+C*(n+1)) (fun n => S (n*2)+C*(n+1)) := by
  obtain ⟨E,A,c,hc,h₁⟩ := location_transfer hd
  obtain ⟨B,d,hd',h₂⟩ := plane_decision D
  refine ⟨E,A,B,c+d,by omega,fun P T S hp => ?_⟩
  simpa only [Nat.add_mul,Nat.add_assoc] using h₂ _ _ _ (h₁ P T S hp)

theorem location_exponent (D : ℕ) (hd : 2 ≤ D)
    (hard : ¬ ∃ (M : Machine) (T S : ℕ → ℕ), DegeneracySolver D M T S ∧ Faster D T) :
    ¬ ∃ (P : Machine) (T S : ℕ → ℕ), LocationSolver D P T S ∧ Faster D T := by
  rintro ⟨P,T,S,hp,ht⟩
  obtain ⟨E,A,B,C,_,hlink⟩ := location_decision hd
  exact hard ⟨_,_,_,hlink P T S hp,Faster.transfer hd ht C⟩

end
end Lumii.Driver
