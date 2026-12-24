import Lumii.PlaneCut.Ram.Halve.Radix

/-!
Decode one pending sign and prepare both binomial evaluations. The
candidate discrepancies on tape 0 remain uncommitted until both sums
have been accumulated across every mask.
-/

namespace Lumii.PlaneCut.Ram.Halve
noncomputable section
open scoped Classical
open Input Rewrite Reduce Reduce.Table

private def quad : Expr 7 := (.add .one .one : Expr 7).add (.add .one .one)
private def packed := quad.mul (.load 2)
private def digit : Expr 7 := .le .one packed (.le (.add .one .one) packed .one .zero)
  (.sub .zero .one)

def decode : Rule Unit :=
  let l : Expr 7 := .load 5
  let m := (Expr.load (1 : Fin 7)).sub (digit.mul digit)
  let a := (Expr.load (0 : Fin 7)).add digit
  let b := (Expr.load (0 : Fin 7)).sub digit
  let u := packed.sub (.add .one digit)
  ⟨4,0,3,0,.send () ⟨[l,m,a,l,m,b,.load 6,l,.load 4,.load 3],[u,m,a,b],[],[]⟩⟩

def acc (i l : ℕ) (a b : ℝ) (s : List ℝ) := (i:ℝ)::(l:ℝ)::a::b::s

def trialArgs (l : ℕ) (R P : Pairs) (x : List Key) (s : List ℝ) :=
  (l:ℝ)::(listMixed R x:ℝ)::listDiscrepancy P x::s

private theorem digit_val (v : Fin 7 → ℝ) : digit.val v = headDiff (v 2) := by
  have hq : quad.val v = 4 := by norm_num [quad,Expr.val]
  simp only [digit,packed,Expr.val,hq,headDiff,one_add_one_eq_two,zero_sub]

theorem decode_eval (i l : ℕ) (p : Key × Key) (R P : Pairs) (x : List Key) (a b : ℝ) :
    decode.eval ⟨acc i l a b [],[],List.ofFn (row (p::R) P x),[]⟩ =
      ((),⟨trialArgs l R (p::P) x (trialArgs l R (p.swap::P) x (acc i l a b [])),
        List.ofFn (pending p R P x),[],[]⟩) := by
  let v := (⟨acc i l a b [],[],List.ofFn (row (p::R) P x),[]⟩ : Stacks).inputs 7
  have hw : digit.val v = diff p x := (digit_val v).trans (head_eq ..)
  have he : packed.val v = 4*radix x (p::R) := by
    change (1+1+(1+1):ℝ)*radix x (p::R) = _
    ring
  let d := digit.val v
  let m := (listMixed (p::R) x:ℝ)-d*d
  let u := packed.val v - (1+d)
  let t := listDiscrepancy P x
  change ((),(⟨[l,m,t+d,l,m,t-d,i,l,a,b],[u,m,t+d,t-d],[],[]⟩ : Stacks)) = _
  simp only [u,m,t,d,hw,he,tail_eq,mixed_eq,plus_eq,minus_eq]
  rfl

theorem decode_run (i l : ℕ) (p : Key × Key) (R P : Pairs) (x : List Key) (a b : ℝ)
    (s L A S : List ℝ) :
    (Part.line decode).Runs ⟨acc i l a b s,L,List.ofFn (row (p::R) P x) ++ A,S⟩
      ⟨trialArgs l R (p::P) x (trialArgs l R (p.swap::P) x (acc i l a b s)),
        List.ofFn (pending p R P x) ++ L,A,S⟩
      (Part.line decode).size (27+s.length+L.length+A.length+S.length+(Part.line decode).size) := by
  have h := Part.line_run decode _ _ ⟨s,L,A,S⟩ ⟨rfl,rfl,rfl,rfl⟩
    (decode_eval i l p R P x a b)
  refine h.mono le_rfl ?_
  rw [Quad.join_size]
  simp only [Quad.size,acc,List.length_cons,List.length_nil,List.length_ofFn]
  omega

def slide : Rule Unit :=
  ⟨4,0,0,0,.send () ⟨[.load 2,.load 1,.load 0,.load 3],[],[],[]⟩⟩

theorem slide_run (u l m d : ℝ) (s L A S : List ℝ) :
    (Part.line slide).Runs ⟨u::l::m::d::s,L,A,S⟩ ⟨l::m::d::u::s,L,A,S⟩
      (Part.line slide).size (24+s.length+L.length+A.length+S.length+(Part.line slide).size) := by
  have h := Part.line_run slide ⟨[u,l,m,d],[],[],[]⟩ ⟨[l,m,d,u],[],[],[]⟩
    ⟨s,L,A,S⟩ ⟨rfl,rfl,rfl,rfl⟩ rfl
  refine h.mono le_rfl ?_
  rw [Quad.join_size]
  simp only [Quad.size,List.length_cons,List.length_nil]; omega

def addBoth : Rule Unit :=
  ⟨6,0,0,0,.send () ⟨[.load 3,.load 2,.add (.load 1) (.load 4),.add (.load 0) (.load 5)],
    [],[],[]⟩⟩

theorem addBoth_run (i l : ℕ) (a b u v : ℝ) (s L A S : List ℝ) :
    (Part.line addBoth).Runs ⟨v::u::acc i l a b s,L,A,S⟩ ⟨acc i l (a+u) (b+v) s,L,A,S⟩
      (Part.line addBoth).size (26+s.length+L.length+A.length+S.length+(Part.line addBoth).size) := by
  have h := Part.line_run addBoth ⟨v::u::acc i l a b [],[],[],[]⟩
    ⟨acc i l (a+u) (b+v) [],[],[],[]⟩ ⟨s,L,A,S⟩ ⟨rfl,rfl,rfl,rfl⟩ rfl
  refine h.mono le_rfl ?_
  rw [Quad.join_size]
  simp only [Quad.size,acc,List.length_cons,List.length_nil]; omega

end
end Lumii.PlaneCut.Ram.Halve
