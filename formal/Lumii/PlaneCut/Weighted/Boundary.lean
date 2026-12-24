import Lumii.PlaneCut.Weighted.Block
import Lumii.PlaneCut.Weighted.Stream
import Lumii.PlaneCut.Weighted.Reindex
import Lumii.PlaneCut.Ram.Segment

/-! Sparse events carry the complete row. Incident keys therefore
recover both weights without any search, even at a simultaneous tie. -/

namespace Lumii.PlaneCut.Input.Block
noncomputable section
open scoped Classical

/-- `reads` counts whole row contributions, `calls` sort comparisons. -/
structure Result where
  answer : Answer
  reads : ℕ
  calls : ℕ

variable (D : Block)

def search (b : ℝ) : Direct.Cut → Result
  | .vertex x => ⟨(x,b+D.score x),D.data.length,0⟩
  | .edge e =>
    let r := Sweep.stream D.data (Ram.hits e ∘ Row.key) (fun a t => a.pay (Ram.path e t)) b e.lo e.hi
    ⟨(Ram.path e r.1.1,r.1.2),r.2.1,r.2.2⟩

def batchCap (k : ℕ) := 2*k * Nat.clog 2 (2*k)

variable {D} {w v : Weight}

theorem search_spec (h : D.Agrees w v) (b : ℝ) (f : Direct.Cut) :
    let s := D.search b f
    s.answer = f.feature.search D.keys w v b ∧ s.reads = f.feature.checks D.keys ∧
      s.calls ≤ batchCap D.data.length := by
  cases f with
  | vertex x => simp [search,Direct.Cut.feature,Feature.search,Feature.checks,h.score,keys_card]
  | edge z =>
    let e := z.edge
    obtain ⟨eq,ev,hc⟩ := Sweep.stream_spec D.data D.nodup (z.hits ∘ Row.key)
      (e.contacts ∘ Row.key) (fun r => z.hits_spec r.key) (fun a t => a.pay (e.path t))
      b e.lo e.hi
    obtain ⟨hr,he⟩ := Sweep.start_reindex D.entries Row.key D.inj e.contacts
      (fun r t => r.pay (e.path t)) (e.values w v) (fun _ hm _ => h.pay hm _) b e.lo e.hi
    rw [entries_image] at hr he
    have answer := eq.trans hr
    have count := ev.trans (congrArg (D.data.length + ·) he)
    dsimp only [e] at answer count
    simp only [search,Direct.Cut.feature,Ram.hits_eq,Ram.path_eq,z.path_eq,z.lo_eq,z.hi_eq,
      Feature.search,Edge.search,
      Feature.checks,keys_card]
    rw [answer]
    exact ⟨rfl,count,hc⟩

def boundary (D : Block) (b : ℝ) : List Direct.Cut → Answer → Result
  | [], acc => ⟨acc,0,0⟩
  | f :: L, acc =>
    let s := D.search b f
    let r := boundary D b L (best acc s.answer)
    ⟨r.answer,s.reads+r.reads,s.calls+r.calls⟩

theorem boundary_spec (h : D.Agrees w v) (b : ℝ) (L : List Direct.Cut) (acc : Answer) :
    let r := D.boundary b L acc
    r.answer = (L.map Direct.Cut.feature).foldl (fun a f => best a (f.search D.keys w v b)) acc ∧
      r.reads ≤ L.length * (9*D.data.length) ∧ r.calls ≤ L.length * batchCap D.data.length := by
  induction L generalizing acc with
  | nil => simp [boundary]
  | cons f L ih =>
    obtain ⟨he,hr,hc⟩ := search_spec h b f
    obtain ⟨e,r,s⟩ := ih (best acc (f.feature.search D.keys w v b))
    have hf := Feature.checks_le D.keys f.feature
    rw [keys_card] at hf
    simp only [boundary,he,hr,List.map_cons,List.foldl_cons,List.length_cons,Nat.succ_mul L.length]
    exact ⟨e,by omega,by omega⟩

end
end Lumii.PlaneCut.Input.Block
