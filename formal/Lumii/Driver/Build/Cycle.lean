import Lumii.Driver.Cycle
import Lumii.Driver.Build.Header

/-! Compile a counted fold whose body may consult the entire input on every call. -/

open Lumii.PlaneCut.Ram Lumii.PlaneCut.Ram.Rewrite

namespace Lumii.Driver.Build

variable {X A B H : Type} [Pack A] [Pack B] [Pack H] {I : X → Type} {k : ℕ}

def Cmd.cycle (p : Cmd (A × H × B) H) : Part :=
  let i := Net.refl (ℝ × ℝ × A × H × B)
  let enter := i.snd.fst.pair (i.fst.pair i.snd.snd)
  let i := Net.refl (ℝ × A × H × B)
  let j := Net.refl ((ℝ × A × H × B) × H)
  let mid := (p.before i.snd).after (j.fst.fst.pair (j.fst.snd.fst.pair j.snd))
  let j := Net.refl (ℝ × ℝ × A × H)
  let leave := j.snd.fst.pair (j.fst.pair j.snd.snd)
  (enter.header.seq (mid.part.seq leave.header)).times

theorem cycle {p : Cmd (A × H × B) H}
    (L : (x : X) → List (I x)) (a : X → A) (b : (x : X) → I x → B)
    (h : X → H) (step : (x : X) → H → I x → H)
    (hc : p.Rep k (fun t : Σ x, H × I x => (a t.1,t.2.1,b t.1 t.2.2))
      (fun t => (L t.1).map (b t.1)) (fun t => step t.1 t.2.1 t.2.2)) :
    Executes (k+1) (fun x => (L x).length)
      (fun x s => Part.counted (L x).length
        (frame (a x,h x) ((L x).map (b x)) (rows ((L x).map (b x)) ++ s)))
      (fun x s => frame (a x,(L x).foldl (step x) (h x)) ((L x).map (b x)) s) p.cycle := by
  let Z := ℝ × (Σ x, H × I x)
  let R (t : Z) := (L t.2.1).map (b t.2.1)
  let u (t : Z) := (a t.2.1,t.2.2.1,b t.2.1 t.2.2.2)
  let v (t : Z) := (a t.2.1,step t.2.1 t.2.2.1 t.2.2.2)
  have i := Net.Rep.refl (fun t : Z => (t.1,u t))
  have j := Net.Rep.refl (fun t : Z => ((t.1,u t),(v t).2))
  have mid := (((hc.pull (fun t : Z => t.2)).before i.snd).after
    (j.fst.fst.pair (j.fst.snd.fst.pair j.snd))).executes
  have i := Net.Rep.refl (fun t : Z => (t.1,((R t).length : ℝ),u t))
  have j := Net.Rep.refl (fun t : Z => (((R t).length : ℝ),t.1,v t))
  have enter := (i.snd.fst.pair (i.fst.pair i.snd.snd)).header R k
  have leave := (j.snd.fst.pair (j.fst.pair j.snd.snd)).header R k
  unfold layout frame at mid
  simp only [u,v,words_prod,words_real,List.cons_append,List.nil_append] at enter mid leave
  obtain ⟨c,hp⟩ := enter.seq (mid.seq leave)
  unfold Executes Cmd.cycle
  simpa only [pow_succ,Nat.zero_add] using
    Driver.cycle_loop (T := fun i => (i+1)^k) (S := fun _ => 0)
      (fun i => by positivity) L a b h step _ c
      (by
        intro t s
        simpa only [len,R,words_prod,words_real,List.cons_append,List.nil_append,Nat.zero_add]
          using hp t s)

end Lumii.Driver.Build
