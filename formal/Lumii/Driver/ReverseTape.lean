import Lumii.Driver.PairOrder
import Lumii.Driver.CapMachine

/-! Lift each planar row to two consecutive cap rows and save a point
outside all the disks in the header. -/

open Lumii.SphereChart Lumii.CapTransfer Lumii.PlaneCut
open Lumii.PlaneCut.Ram Lumii.PlaneCut.Ram.Rewrite

namespace Lumii.Driver
noncomputable section

def inputRows {n : ℕ} (z : Fin n → Plane) (q w v : Fin n → ℝ) :=
  (List.finRange n).map (fun i => (⟨(z i,Real.sqrt (q i)),w i,v i⟩ : Input.Row))

def liftedRows {n : ℕ} (z : Fin n → Plane) (q w v : Fin n → ℝ) (i : Fin (n*2)) :=
  (planarCapNormal z q w v (pairIndex n i),planarCapThreshold z q w v (pairIndex n i),
    planarCapWeight z q w v (pairIndex n i))

private structure ReverseInput where
  n : ℕ
  z : Fin n → Plane
  q : Fin n → ℝ
  w : Fin n → ℝ
  v : Fin n → ℝ
  hq : ∀ i, 0 < q i

theorem reverse_tape : ∃ (E : Part) (C : ℕ),
    ∀ (n : ℕ) (z : Fin n → Plane) (q w v : Fin n → ℝ), (∀ i, 0 < q i) →
      E.Runs ⟨[(n:ℝ)],rows (inputRows z q w v),[],[]⟩
        ⟨[((n*2:ℕ):ℝ)] ++ words (farRight z q),
          rows ((List.finRange (n*2)).map (liftedRows z q w v)),[],[]⟩
        (C*(n+1)) (C*(n+1)) := by
  let m := ReverseInput.n
  let data (x : ReverseInput) (i : Fin (m x)) := (x.z i,Real.sqrt (x.q i),x.w i,x.v i)
  let cap (x : ReverseInput) (p : Fin (m x) × Bool) :=
    (planarCapNormal x.z x.q x.w x.v p,planarCapThreshold x.z x.q x.w x.v p,
      planarCapWeight x.z x.q x.w x.v p)
  let pair x i := (cap x (i,false),cap x (i,true))
  let far (x : ReverseInput) := farRight x.z x.q
  let view := fun t : Σ x, Fin (m x) => data t.1 t.2
  have i := Circuit.refl view
  have qr : Circuit view (fun t => t.1.q t.2) :=
    i.snd.fst.sq.congr fun t => Real.sq_sqrt (t.1.hq t.2).le
  have first : Computes 1 (blank ReverseInput) (tape (order m) data) far := by
    let f (x : ReverseInput) (j : Fin (m x)) := |x.z j 0| + |x.q j| + 1
    have j := Circuit.refl (fun t : Σ x, Fin (m x) => ((),view t))
    have sum := total (a := blank ReverseInput) (b := data) (order m) (order_all m) f
      (j.snd.trans (((i.fst.coord 0).abs.add qr.abs).add (Circuit.one view)))
    let arg (x : ReverseInput) := ((),∑ k, f x k)
    exact sum.after (((Circuit.one arg).add (Circuit.refl arg).snd).plane (Circuit.zero arg))
  have make : Flow 1 m (layout far (tape (order m) data))
      (layout far (tape (order m) pair)) := by
    have d := i.fst.norm.sq.sub qr
    have one := Circuit.one view
    have two := Circuit.two view
    have disk : Circuit view (fun t => diskNormal (t.1.z t.2) (t.1.q t.2)) := by
      apply Circuit.vec.mpr
      intro k
      fin_cases k
      · exact two.mul (i.fst.coord 0)
      · exact two.mul (i.fst.coord 1)
      · exact d.sub one
    have ext : Circuit view (fun t => exteriorNormal (t.1.z t.2) (t.1.q t.2)) := by
      apply Circuit.vec.mpr
      intro k
      fin_cases k
      · exact two.neg.mul (i.fst.coord 0)
      · exact two.neg.mul (i.fst.coord 1)
      · exact one.sub d
    have j := Circuit.refl (fun t : Σ x, Fin (m x) => (far t.1,view t))
    exact Driver.convert (a := far) (b := data) (c := pair) (j.snd.trans
      ((disk.pair ((one.add d).pair i.snd.snd.fst)).pair
        (ext.pair ((one.add d).neg.pair i.snd.snd.snd))))
  have j := Circuit.refl (fun x => ((m x:ℝ),far x))
  have count := header ((j.fst.add j.fst).pair j.snd) (tape (order m) pair) 1
  have run : Flow 1 m (layout (blank ReverseInput) (tape (order m) data))
      (layout far (tape (order (fun x => m x * 2)) (fun x k => cap x (pairIndex (m x) k)))) := by
    refine Flow.seq (Flow.congr first (by simp [len,order]) (fun _ _ => rfl) (fun _ _ => rfl))
      (make.seq (count.congr (by simp [len,order]) ?_ ?_))
    · intro x s
      simp [layout,frame,order]
    · intro x s
      simp only [layout,frame,tape,order,List.length_map,List.length_finRange,
        words_prod,words_real,List.cons_append,List.nil_append,Nat.cast_add,mul_two]
      exact congrArg (fun l => Quad.mk (((m x:ℝ) + m x) :: (words (far x) ++ s)) l [] [])
        (pair_rows (cap x))
  obtain ⟨E,C,h⟩ := run
  refine ⟨E,C,fun n z q w v hq => ?_⟩
  let x : ReverseInput := ⟨n,z,q,w,v,hq⟩
  have hin : rows ((List.finRange (m x)).map (data x)) = rows (inputRows z q w v) := by
    simp only [rows,inputRows,List.flatMap_map,data,words_prod]
    rfl
  simpa only [layout,frame,hin,tape,order,List.length_map,List.length_finRange,blank,
    words_unit,List.append_nil,List.length_nil,Nat.add_zero,pow_one] using! h x []

end
end Lumii.Driver
