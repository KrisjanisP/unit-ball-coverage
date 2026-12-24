import Lumii.Driver.Isolated
import Lumii.Driver.MatchSearch
import Lumii.Driver.Partners

/-!
No correspondence is supplied. The lists are interleaved in arbitrary
orders. The label tape has one word per source: zero if
unmatched, and the target's zero-based label plus one otherwise.
-/

open Lumii.SphereChart Lumii.PlaneCut.Ram.Scan

namespace Lumii.Driver.Consensus
noncomputable section

private structure Clouds where
  n : ℕ
  p : Fin n → Space
  q : Fin n → Space

private def result (x : Clouds) := matchResult x.p x.q
private def records (x : Clouds) := numbered x.p x.q

theorem unpaired_machine :
    ∃ (M : Machine) (C : ℕ), 0 < C ∧
      ∀ (n : ℕ) (p q : Fin n → Space), Separated p → Separated q →
        ∃ (t : Space) (J : Finset (Fin n × Fin n)) (f : Fin n → ℝ),
          MatchingAt p q t J ∧ MatchingOpt p q J.card ∧
          (∀ i, (f i = 0 ↔ ∀ j, (i,j) ∉ J) ∧ ∀ j, f i = (j.val:ℝ) + 1 ↔ (i,j) ∈ J) ∧
          RunsOn M (start () (fun i => (p i,q i)))
            ⟨words (t,(J.card:ℝ)),(List.finRange n).map f,[],[]⟩
            (C * (n + 1)^4) (C * (n + 1)) := by
  have first := match_search (n := Clouds.n) Clouds.p Clouds.q
  have last := partner_table (n := Clouds.n) Clouds.p Clouds.q result
  obtain ⟨M,C,hC,h⟩ := (first.seq (last.weaken (by decide))).machine
  refine ⟨M,C,hC,fun n p q hp hq => ?_⟩
  let z := matchResult p q
  obtain ⟨feas,value,opt⟩ := separated_matching hp hq
  refine ⟨z.1,contacts p q z.1,partner p q z.1,feas,opt,partner_spec feas,?_⟩
  rw [← value]
  simpa only [layout,frame,start,blank,order,tape,List.length_map,List.length_finRange,
    List.append_nil,result,z,Prod.mk.eta] using h ⟨n,p,q⟩

/-- In the count interface the translation and the matching are private.
The machine is valid for real separated clouds without further restrictions. -/
theorem separated_count_machine :
    ∃ (M : Machine) (C : ℕ), 0 < C ∧
      ∀ (n : ℕ) (p q : Fin n → Space), Separated p → Separated q →
        ∃ k, MatchingOpt p q k ∧ RunsOn M (start () (fun i => (p i,q i)))
          ⟨[(k:ℝ)],[],[],[]⟩ (C * (n + 1)^4) (C * (n + 1)) := by
  let S := tape (order Clouds.n) records
  let count (x : Clouds) := (result x).2
  have first := match_search (n := Clouds.n) Clouds.p Clouds.q
  have get : Flow 1 Clouds.n (layout result S) (layout count S) :=
    Flow.congr ((Circuit.refl result).snd.compute S 1) (by simp [S,len,order])
      (fun _ _ => rfl) (fun _ _ => rfl)
  have drop := labels (n := Clouds.n) count records (fun _ _ => false) (Circuit.bool _ false)
  obtain ⟨M,C,hC,h⟩ := (first.seq ((get.seq drop).weaken (by decide))).machine
  refine ⟨M,C,hC,fun n p q hp hq => ?_⟩
  obtain ⟨_,value,opt⟩ := separated_matching hp hq
  refine ⟨_,opt,?_⟩
  rw [← value]
  simpa [layout,frame,start,blank,order,tape,result,count,indices] using h ⟨n,p,q⟩

theorem unpaired_count_machine :
    ∃ (M : Machine) (C : ℕ), 0 < C ∧
      UnpairedCount M (fun n => C * (n + 1)^4) (fun n => C * (n + 1)) := by
  obtain ⟨M,C,hC,h⟩ := separated_count_machine
  exact ⟨M,C,hC,fun n p q hp hq => h n p q hp.2.1 hq.2.1⟩

end
end Lumii.Driver.Consensus
