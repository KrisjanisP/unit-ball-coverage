import Lumii.Localize.PeelSteps

/-!
Fixed header changes. The auxiliary stack saves the caller record and
the original count during the first scan. During the second it saves
the two counts needed after the overlap has been restored.
-/

open Lumii.Driver Lumii.Driver.Build Lumii.PlaneCut.Ram Lumii.PlaneCut.Ram.Rewrite

namespace Lumii.Localize.Peel

variable {B I : Type} [Pack B]

def start (A : Type) [Pack A] (u : Net B ℝ) :
    Net ((ℝ × A × B) × Unit × Unit × Unit) ((ℝ × ℝ × ℝ) × Unit × B × (ℝ × A)) :=
  let f := Net.refl ((ℝ × A × B) × Unit × Unit × Unit)
  let one := Net.one ((ℝ × A × B) × Unit × Unit × Unit)
  let z := f.fst.snd.snd
  let d := (z.trans u).add (one.add one)
  let out := f.fst.fst.pair ((Net.zero _).pair d)
  out.pair (f.snd.fst.pair (z.pair (f.fst.fst.pair f.fst.snd.fst)))

def turn :
    Net ((ℝ × ℝ) × Unit × Unit × ℝ) ((ℝ × ℝ × ℝ) × Unit × Unit × (ℝ × ℝ)) :=
  let f := Net.refl ((ℝ × ℝ) × Unit × Unit × ℝ)
  let one := Net.one ((ℝ × ℝ) × Unit × Unit × ℝ)
  let r := f.snd.snd.snd.sub f.fst.fst
  let d := f.fst.snd.add (one.add one)
  let out := r.pair ((Net.zero _).pair d)
  out.pair (f.snd.fst.pair (f.snd.snd.fst.pair ((f.fst.fst.add one).pair r)))

abbrev Final (A : Type) := ℝ × A × ℝ
abbrev Saved (A : Type) := ℝ × Final A

def prepare (A : Type) [Pack A] :
    Net ((ℝ × ℝ) × Unit × Unit × (ℝ × ℝ × A)) ((ℝ × Saved A) × Unit × Unit × Unit) :=
  let f := Net.refl ((ℝ × ℝ) × Unit × Unit × (ℝ × ℝ × A))
  let aux := f.snd.snd.snd
  let header := (aux.fst.add f.fst.fst).pair (aux.snd.snd.pair aux.snd.fst)
  let out := f.fst.fst.pair (aux.fst.pair header)
  out.pair (f.snd.fst.pair (f.snd.snd.fst.pair f.snd.fst))

variable {A : Type} [Pack A] {u : Net B ℝ} {b : I → B} {v : I → ℝ}

theorem start_step (hu : u.Rep b v) (i : I) (n : ℝ) (a : A) (s : List ℝ) :
    Step (start A u).part ⟨n :: (words a ++ (words (b i) ++ s)),[],[],[]⟩
      ⟨n :: 0 :: (v i + 2) :: s,[],words (b i),n :: words a⟩ (cost (start A u)) := by
  let input (j : I) := ((n,a,b j),(),(),())
  have f := Net.Rep.refl input
  have one := Net.Rep.one input
  have z := f.fst.snd.snd
  have d := (z.trans hu).add (one.add one)
  have out := f.fst.fst.pair ((Net.Rep.zero input).pair d)
  have h : (start A u).Rep input (fun j => ((n,0,v j + (1+1)),(),b j,(n,a))) :=
    out.pair (f.snd.fst.pair (z.pair (f.fst.fst.pair f.fst.snd.fst)))
  simpa only [input,ports,Quad.join,words_prod,words_unit,words_real,List.append_assoc,
    List.cons_append,List.nil_append,List.append_nil,one_add_one_eq_two] using
    ports_step h i ⟨s,[],[],[]⟩

theorem turn_step (p r : ℕ) (x : ℝ) (s t a : List ℝ) :
    Step turn.part ⟨(p:ℝ) :: (x + 2) :: s,[],t,((p+r:ℕ):ℝ) :: a⟩
      ⟨(r:ℝ) :: 0 :: (x + 4) :: s,[],t,((p+1:ℕ):ℝ) :: (r:ℝ) :: a⟩ (cost turn) := by
  let input (_ : Unit) := (((p:ℝ),x+2),(),(),((p+r:ℕ):ℝ))
  have f := Net.Rep.refl input
  have one := Net.Rep.one input
  have rem := f.snd.snd.snd.sub f.fst.fst
  have d := f.fst.snd.add (one.add one)
  have out := rem.pair ((Net.Rep.zero input).pair d)
  have h : turn.Rep input (fun _ => (((r:ℝ),0,x+4),(),(),(((p+1:ℕ):ℝ),(r:ℝ)))) := by
    refine (out.pair (f.snd.fst.pair (f.snd.snd.fst.pair
      ((f.fst.fst.add one).pair rem)))).congr ?_
    intro j
    simp only [input,Nat.cast_add,Nat.cast_one,add_sub_cancel_left,
      show x+2+(1+1) = x+4 by ring]
  simpa only [input,ports,Quad.join,words_prod,words_unit,words_real,List.append_assoc,
    List.cons_append,List.nil_append] using ports_step h () ⟨s,[],t,a⟩

theorem prepare_step (p k : ℕ) (d r : ℝ) (a : A) (s t : List ℝ) :
    Step (prepare A).part ⟨(k:ℝ) :: d :: s,[],t,(p:ℝ) :: r :: words a⟩
      ⟨(k:ℝ) :: (p:ℝ) :: ((p+k:ℕ):ℝ) :: (words a ++ (r :: s)),[],t,[]⟩
      (cost (prepare A)) := by
  let input (_ : Unit) := (((k:ℝ),d),(),(),((p:ℝ),r,a))
  have f := Net.Rep.refl input
  have aux := f.snd.snd.snd
  have header := (aux.fst.add f.fst.fst).pair (aux.snd.snd.pair aux.snd.fst)
  have out := f.fst.fst.pair (aux.fst.pair header)
  have h : (prepare A).Rep input (fun _ => (((k:ℝ),(p:ℝ),(p:ℝ)+k,a,r),(),(),())) :=
    out.pair (f.snd.fst.pair (f.snd.snd.fst.pair f.snd.fst))
  simpa only [input,ports,Quad.join,words_prod,words_unit,words_real,List.append_assoc,
    List.cons_append,List.nil_append,List.append_nil,Nat.cast_add] using
    ports_step h () ⟨s,[],t,[]⟩

end Lumii.Localize.Peel
