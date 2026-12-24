import Lumii.PlaneCut.Ram.Events.Gate

/-!
Use the first bucket header to choose the initial gap. Reverse the rows
before scoring so that the scoring pass restores the caller's row order.
-/

namespace Lumii.PlaneCut.Ram.Events
noncomputable section
open Input Direct Sweep Rewrite

private def chooseGap : Rule Unit :=
  let Z : List (Expr 11) := [.load 7,.load 6,.load 5,.load 4,.load 3,.load 2]
  let t : Expr 11 := .div (.add (.load 3) (.load 9)) (.add .one .one)
  ⟨8,3,0,0,.send () ⟨.load 1::.load 1::t::.load 0::Z,[.load 8,.load 9,.load 10],[],[]⟩⟩

private theorem choose_gap_header (z : Segment) (k b n t y : ℝ) (s L A S : List ℝ) :
    (Part.line chooseGap).Runs ⟨cut z ++ k::b::s,n::t::y::L,A,S⟩
      ⟨k::k::mid z.lo t::b::(cut z ++ s),n::t::y::L,A,S⟩
      (Part.line chooseGap).size (31+s.length+L.length+A.length+S.length+(Part.line chooseGap).size) := by
  have h := Part.line_run chooseGap ⟨cut z ++ [k,b],[n,t,y],[],[]⟩
    ⟨k::k::mid z.lo t::b::cut z,[n,t,y],[],[]⟩ ⟨s,L,A,S⟩ ⟨rfl,rfl,rfl,rfl⟩ (by
      change ((), (⟨k::k::((cutWords (.edge z) 4+t)/(1+1))::b::cut z,[n,t,y],[],[]⟩ :
        Stacks)) = _
      rw [lo_eq,mid]
      norm_num)
  have hin : (cut z ++ [k,b]) ++ s = cut z ++ k::b::s := List.append_assoc ..
  change (Part.line chooseGap).Runs ⟨(cut z ++ [k,b]) ++ s,n::t::y::L,A,S⟩
    ⟨k::k::mid z.lo t::b::(cut z ++ s),n::t::y::L,A,S⟩ _ _ at h
  rw [hin] at h
  refine h.mono le_rfl ?_
  rw [Quad.join_size]
  simp only [Quad.size,cut_length,List.length_append,List.length_cons,List.length_nil]
  omega

private theorem choose_gap_run (z : Segment) (G : Groups) (k b : ℝ) (s L A S : List ℝ) :
    (Part.line chooseGap).Runs ⟨cut z ++ k::b::s,buckets z.hi G ++ L,A,S⟩
      ⟨k::k::gap z G::b::(cut z ++ s),buckets z.hi G ++ L,A,S⟩ (Part.line chooseGap).size
      (31+(buckets z.hi G).length+s.length+L.length+A.length+S.length+(Part.line chooseGap).size) := by
  cases G with
  | nil =>
    exact (choose_gap_header z k b 0 z.hi z.hi s L A S).mono le_rfl (by simp [buckets])
  | cons g G =>
    rcases g with ⟨t,Y⟩
    have h := choose_gap_header z k b Y.length t (mid t (first z.hi G)) s
      ((flatten rowWords Y ++ buckets z.hi G) ++ L) A S
    refine h.mono le_rfl ?_
    simp only [buckets,List.length_cons,List.length_append]
    omega

private def feeWires : Fin 12 → Expr 14 :=
  ![.load 10,.load 9,.load 8,.load 7,.load 6,.load 5,.load 12,
    .load 4,.load 3,.load 2,.load 1,.load 0]

private def scoreRow : Rule Unit :=
  let Z : List (Expr 14) := [.load 10,.load 9,.load 8,.load 7,.load 6,.load 5]
  ⟨9,0,5,0,.send () ⟨.load 13::.load 12::(.add (.load 11) (payAt.plug feeWires))::Z,
    [],[],[.load 4,.load 3,.load 2,.load 1,.load 0]⟩⟩

private def scoreInput (n : ℕ) (z : Segment) (r : Row) (x b : ℝ) : Stacks :=
  ⟨(n:ℝ)::x::b::cut z,[],List.ofFn (rowWords r),[]⟩

private theorem score_eval (n : ℕ) (z : Segment) (r : Row) (x b : ℝ) :
    scoreRow.eval (scoreInput n z r x b) =
      ((),⟨(n:ℝ)::x::(b+fee z r x)::cut z,[],[],List.ofFn (rowWords r)⟩) := by
  let v := (scoreInput n z r x b).inputs 14
  have hv : (fun i => (feeWires i).val v) = Fin.append (pointInput z x) (rowWords r) := by
    funext j
    fin_cases j <;> rfl
  have hp : (payAt.plug feeWires).val v = fee z r x := by
    rw [Expr.val_plug,hv,payAt_eq]
    rfl
  change ((), (⟨(n:ℝ)::x::(b+(payAt.plug feeWires).val v)::cut z,[],[],
    List.ofFn (rowWords r)⟩ : Stacks)) = _
  rw [hp]

private theorem score_row (n : ℕ) (z : Segment) (r : Row) (x b : ℝ) (s L A S : List ℝ) :
    (Part.line scoreRow).Runs
      ⟨(n:ℝ)::x::b::(cut z ++ s),L,List.ofFn (rowWords r) ++ A,S⟩
      ⟨(n:ℝ)::x::(b+fee z r x)::(cut z ++ s),L,A,List.ofFn (rowWords r) ++ S⟩
      (Part.line scoreRow).size (34+s.length+L.length+A.length+S.length+(Part.line scoreRow).size) := by
  have h := Part.line_run scoreRow _ _ ⟨s,L,A,S⟩ ⟨rfl,rfl,rfl,rfl⟩ (score_eval n z r x b)
  refine h.mono le_rfl ?_
  rw [Quad.join_size]
  simp only [scoreInput,Quad.size,List.length_cons,List.length_nil,List.length_ofFn,cut_length]
  omega

private def score := (Part.line scoreRow).times

private theorem score_run (z : Segment) (X : List Row) (x b : ℝ) (s L A S : List ℝ) :
    score.Runs ⟨(X.length:ℝ)::x::b::(cut z ++ s),L,flatten rowWords X ++ A,S⟩
      ⟨x::(b+(X.map fun r => fee z r x).sum)::(cut z ++ s),L,A,flatten rowWords X.reverse ++ S⟩
      (score.size*(X.length+1))
      (30+5*X.length+s.length+L.length+A.length+S.length+score.size) := by
  have hsize : score.size = Part.countGate.size+(Part.line scoreRow).size := rfl
  induction X generalizing b S with
  | nil =>
    have h := Part.zero_times (Part.line scoreRow) ⟨x::b::(cut z ++ s),L,A,S⟩
    simp only [List.reverse_nil,flatten,List.flatMap_nil,List.nil_append,List.map_nil,List.sum_nil,
      add_zero,List.length_nil,Nat.cast_zero,Nat.zero_add,Nat.mul_one]
    refine h.mono (by omega) ?_
    simp only [Quad.size,List.length_cons,List.length_append,cut_length]
    omega
  | cons r X ih =>
    have ht := ih (b+fee z r x) (List.ofFn (rowWords r) ++ S)
    have hb := score_row X.length z r x b s L (flatten rowWords X ++ A) S
    have hin : flatten rowWords (r::X) ++ A =
        List.ofFn (rowWords r) ++ (flatten rowWords X ++ A) := List.append_assoc ..
    have hout : flatten rowWords (r::X).reverse ++ S =
        flatten rowWords X.reverse ++ (List.ofFn (rowWords r) ++ S) := by
      simp only [List.reverse_cons,flatten,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,
        List.append_nil,List.append_assoc]
    rw [hin,hout,List.length_cons,List.map_cons,List.sum_cons,← add_assoc]
    have step := Part.succ_times (p := Part.line scoreRow) X.length
      (x := ⟨x::b::(cut z ++ s),L,List.ofFn (rowWords r) ++ (flatten rowWords X ++ A),S⟩)
      (y := ⟨x::(b+fee z r x)::(cut z ++ s),L,flatten rowWords X ++ A,List.ofFn (rowWords r) ++ S⟩)
      hb ht
    refine step.mono ?_ ?_
    · rw [Nat.mul_succ score.size (X.length+1)]; omega
    · simp only [Quad.size,List.length_cons,List.length_append,List.length_ofFn,cut_length,
        flatten_length,max_le_iff]
      omega

private def seedBest : Rule Unit :=
  ⟨2,0,0,0,.send () ⟨[.load 1,.load 0,.load 1,.load 0],[],[],[]⟩⟩

private theorem seed_best_run (z : Segment) (x q : ℝ) (s L A S : List ℝ) :
    (Part.line seedBest).Runs ⟨x::q::(cut z ++ s),L,A,S⟩ ⟨state z x q (x,q) s,L,A,S⟩
      (Part.line seedBest).size (28+s.length+L.length+A.length+S.length+(Part.line seedBest).size) := by
  have h := Part.line_run seedBest ⟨[x,q],[],[],[]⟩ ⟨[x,q,x,q],[],[],[]⟩
    ⟨cut z ++ s,L,A,S⟩ ⟨rfl,rfl,rfl,rfl⟩ rfl
  refine h.mono le_rfl ?_
  rw [Quad.join_size]
  simp only [Quad.size,List.length_cons,List.length_append,List.length_nil,cut_length]
  omega

def initial : Part :=
  (((Part.line chooseGap).seq (Part.pass reverseRows)).seq score).seq (Part.line seedBest)

theorem initial_run (z : Segment) (X : List Row) (G : Groups) (b : ℝ) (s L A S : List ℝ) :
    let x := gap z G
    let q := b+(X.map fun a => fee z a x).sum
    initial.Runs ⟨cut z ++ ((X.length:ℝ)::b::s),buckets z.hi G ++ L,A,flatten rowWords X ++ S⟩
      ⟨state z x q (x,q) s,buckets z.hi G ++ L,A,flatten rowWords X ++ S⟩
      (initial.size*(X.length+1))
      (45+12*X.length+(buckets z.hi G).length+s.length+L.length+A.length+S.length+initial.size) := by
  let x := gap z G
  let q := b+(X.map fun a => fee z a x).sum
  let B := buckets z.hi G ++ L
  have ha := choose_gap_run z G X.length b s L A (flatten rowWords X ++ S)
  have hb := reverse_run X ((X.length:ℝ)::x::b::(cut z ++ s)) B A S
  have hc := score_run z X.reverse x b s B A S
  rw [List.length_reverse,List.reverse_reverse,List.map_reverse,List.sum_reverse] at hc
  have hd := seed_best_run z x q s B A (flatten rowWords X ++ S)
  refine (((ha.join hb).join hc).join hd).mono ?_ ?_
  · simp only [initial,Part.seq,Nat.add_mul]
    rw [Nat.mul_succ (Part.line chooseGap).size,Nat.mul_succ (Part.line seedBest).size]
    omega
  · simp only [initial,Part.seq,B,List.length_cons,List.length_append,cut_length,flatten_length,
      max_le_iff]
    omega

end
end Lumii.PlaneCut.Ram.Events
