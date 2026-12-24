import Lumii.PlaneCut.Ram.Events.Delta

/-!
Fold both corrections over the rows of each group. The incoming gap
participates before the event; the final gap participates at termination.
Thus even equal scores give the same witness as the reference sweep.
-/

namespace Lumii.PlaneCut.Ram.Events
noncomputable section
open Input Direct Rewrite Sweep

def process := Part.loop gate (delta.seq (Part.line commit))

theorem process_run (z : Segment) (G : Groups) (hf : filled G)
    (x q : ℝ) (r : ℝ × ℝ) (s L A S : List ℝ) :
    let m := (buckets z.hi G).length
    process.Runs ⟨state z x q r s,buckets z.hi G ++ L,A,S⟩
      ⟨pointResult z (best r (runStream (fee z) z.hi G x q).1) s,L,A,S⟩
      (process.size*m) (34+m+s.length+L.length+A.length+S.length+process.size) := by
  have hl : process.size = gate.size+(delta.size+(Part.line commit).size) := by
    simp only [process,Part.loop,Part.seq]
  induction G generalizing x q r with
  | nil =>
    have h := Part.stop (delta.seq (Part.line commit)) ⟨s,L,A,S⟩ (gate_fields ..) (gate_stop z x q r)
    simp only [runStream,buckets,List.length_cons,List.length_nil]
    refine h.mono (by omega) ?_
    rw [Quad.join_size]
    simp only [args,Quad.size,List.length_append,cut_length,List.length_cons,List.length_nil]
    omega
  | cons g G ih =>
    rcases g with ⟨t,X⟩
    have hn : 0 < X.length := List.length_pos_of_ne_nil (hf (t,X) (by simp))
    have hg : filled G := fun g h => hf g (List.mem_cons_of_mem _ h)
    let y := mid t (first z.hi G)
    let a := adjustStream (fee z) X x t q
    let b := adjustStream (fee z) X x y q
    let old := best r (x,q)
    let R := buckets z.hi G ++ L
    have hb := delta_run z X x t y q q old s R A S
    have hc := commit_run z x t y a b old s R A S
    have ht := ih hg y b (best old (t,a))
    have he := Part.next (s := ⟨s,flatten rowWords X ++ R,A,S⟩)
      (gate_fields ..) (gate_next z x q r X.length t y hn) (hb.join hc) ht
    have hr : best (best old (t,a)) (runStream (fee z) z.hi G y b).1 =
        best r (runStream (fee z) z.hi ((t,X)::G) x q).1 := by
      rw [best_assoc old,best_assoc r,runStream,best_assoc (x,q)]
      rfl
    rw [hr] at he
    dsimp only
    rw [buckets,List.cons_append,List.cons_append,List.cons_append,List.append_assoc]
    refine he.mono ?_ ?_
    · simp only [List.length_cons,List.length_append,flatten_length]
      have hu := Nat.mul_le_mul_right (5*X.length) (show delta.size ≤ process.size by omega)
      have hv := Nat.mul_le_mul_left delta.size (show X.length ≤ 5*X.length by omega)
      simp only [Nat.mul_add,Nat.mul_one]
      omega
    · rw [Quad.join_size]
      simp only [R,args,Quad.size,List.length_cons,List.length_append,List.length_nil,cut_length,
        flatten_length,max_le_iff]
      omega

def finish : Rule Unit :=
  let g : Fin 7 → Expr 8 := ![.load 5,.load 4,.load 3,.load 2,.load 1,.load 0,.load 7]
  ⟨8,0,0,0,.send () ⟨[xAt.plug g,yAt.plug g,.load 6],[],[],[]⟩⟩

theorem finish_run (z : Segment) (r : ℝ × ℝ) (s L A S : List ℝ) :
    (Part.line finish).Runs ⟨pointResult z r s,L,A,S⟩
      ⟨Ram.path z r.1 0::Ram.path z r.1 1::r.2::s,L,A,S⟩
      (Part.line finish).size (28+s.length+L.length+A.length+S.length+(Part.line finish).size) := by
  let v : Stacks := ⟨pointResult z r [],[],[],[]⟩
  let g : Fin 7 → Expr 8 := ![.load 5,.load 4,.load 3,.load 2,.load 1,.load 0,.load 7]
  have hw : (fun i => (g i).val (v.inputs 8)) = pointInput z r.1 := by
    funext j; fin_cases j <;> rfl
  have h := Part.line_run finish v ⟨[Ram.path z r.1 0,Ram.path z r.1 1,r.2],[],[],[]⟩
    ⟨s,L,A,S⟩ ⟨rfl,rfl,rfl,rfl⟩ (by
      change ((),(⟨[(xAt.plug g).val (v.inputs 8),(yAt.plug g).val (v.inputs 8),r.2],
        [],[],[]⟩ : Stacks)) = _
      rw [Expr.val_plug,Expr.val_plug,hw,xAt_eq,yAt_eq])
  refine h.mono le_rfl ?_
  rw [Quad.join_size]
  simp only [v,pointResult,Quad.size,List.length_cons,List.length_append,List.length_nil,cut_length]
  omega

end
end Lumii.PlaneCut.Ram.Events
