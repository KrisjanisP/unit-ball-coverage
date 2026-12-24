import Lumii.PlaneCut.Control.CPU

/-!
Use separate stacks for unread words, kept words, scalar operands, and
suspended frames. No commit shifts the saved parent. The ten immutable
cell words and the five words at the read head supply the entire input
array to each scalar instruction.
-/

namespace Lumii.PlaneCut.Control
noncomputable section
open Ram Input Direct

structure Banks where
  cell : Fin 10 → ℝ
  extra : ℝ
  pc : ℕ
  operands : List ℝ
  kept : List ℝ
  unread : List ℝ
  parents : List ℝ

namespace Banks

def load (c : Cell) (A L : List Row) (e : ℝ) (S : List Frame) : Banks :=
  ⟨cellWords c,e,0,[],flatten rowWords A,flatten rowWords L,stack S⟩

/-- Ten cell fields, the offset and program counter, four stack
lengths and a phase tag. The four stacks are independent. -/
def width (b : Banks) :=
  17+b.operands.length+b.kept.length+b.unread.length+b.parents.length

theorem load_width (c : Cell) (A L : List Row) (e : ℝ) (S : List Frame) :
    (load c A L e S).width = 17 + 5*(A.length+L.length) + saved S := by
  simp only [width,load,List.length_nil,flatten_length,stack_length]; omega

def advance (b : Banks) : Banks :=
  match b.unread with
  | x::y::q::u::w::tail =>
    match Bundle.code[b.pc]? with
    | some op =>
      let v := Fin.append b.cell ![x,y,q,u,w]
      match run v [op] b.operands with
      | some t => { b with pc := b.pc+1, operands := t }
      | none => b
    | none =>
      match b.operands with
      | [fee,ok] =>
        if 1 ≤ ok then
          {b with pc := 0, operands := [], kept := x::y::q::u::w::b.kept, unread := tail}
        else
          {b with pc := 0, operands := [], extra := b.extra+fee, unread := tail}
      | _ => b
  | _ => b

def restore (b : Banks) : Banks :=
  match b.kept with
  | x::y::q::u::w::tail => { b with kept := tail, unread := x::y::q::u::w::b.unread }
  | _ => b

/-- Up to five words can be replaced at the top, with a common suffix. -/
def Local (x y : List ℝ) := ∃ a b s : List ℝ, x = a ++ s ∧ y = b ++ s ∧
  a.length ≤ 5 ∧ b.length ≤ 5

private theorem self (x : List ℝ) : Local x x := ⟨[],[],x,rfl,rfl,by decide,by decide⟩

private theorem pop (x y q u w : ℝ) (s : List ℝ) : Local (x::y::q::u::w::s) s :=
  ⟨[x,y,q,u,w],[],s,rfl,rfl,le_rfl,by decide⟩

private theorem push (x y q u w : ℝ) (s : List ℝ) : Local s (x::y::q::u::w::s) :=
  ⟨[],[x,y,q,u,w],s,rfl,rfl,by decide,le_rfl⟩

theorem locality (b : Banks) :
    b.advance.parents = b.parents ∧ b.restore.parents = b.parents ∧
    Local b.unread b.advance.unread ∧ Local b.kept b.advance.kept ∧
    Local b.unread b.restore.unread ∧ Local b.kept b.restore.kept := by
  have h : b.advance.parents = b.parents ∧ Local b.unread b.advance.unread ∧
      Local b.kept b.advance.kept := by
    unfold advance
    split
    · rename_i x y q u w tail he
      rw [he]
      split
      · dsimp only; split <;> rw [← he] <;> exact ⟨rfl,self _,self _⟩
      · split
        · split
          · exact ⟨rfl,pop ..,push ..⟩
          · exact ⟨rfl,pop ..,self _⟩
        · rw [← he]; exact ⟨rfl,self _,self _⟩
    · exact ⟨rfl,self _,self _⟩
  have g : b.restore.parents = b.parents ∧ Local b.unread b.restore.unread ∧
      Local b.kept b.restore.kept := by
    unfold restore
    split
    · rename_i x y q u w tail he
      rw [he]
      exact ⟨rfl,push ..,pop ..⟩
    · exact ⟨rfl,self _,self _⟩
  exact ⟨h.1,g.1,h.2.1,h.2.2,g.2⟩

private theorem row_cons (r : Row) (L : List Row) : flatten rowWords (r::L) =
    r.key.1 0 :: r.key.1 1 :: r.key.2 :: r.inside :: r.outside :: flatten rowWords L := by
  simp [flatten,rowWords,List.ofFn_succ]

variable (c : Cell) (A : List Row) (r : Row) (L : List Row) (e : ℝ) (S : List Frame)

theorem restore_spec : restore (load c (r::A) L e S) = load c A (r::L) e S := by
  simp only [load,row_cons,restore]

private theorem execute_prefix (p : List (Inst 15)) (hp : p <+: Bundle.code)
    (t : List ℝ) (ht : run (Bundle.input c r) p [] = some t) :
    advance^[p.length] (load c A (r::L) e S) =
      {load c A (r::L) e S with pc := p.length, operands := t} := by
  refine run_iterate (Bundle.input c r) Bundle.code advance
    (fun i s => {load c A (r::L) e S with pc := i, operands := s}) ?_ p hp [] t ht
  intro i s u op hi hu
  simp only [advance,load,row_cons,hi]
  unfold Bundle.input rowWords at hu
  rw [hu]

theorem read_spec :
    advance^[5253] (load c A (r::L) e S) =
      (if Conflict.check c.expand r.key then load c (r::A) L e S
       else load c A L (e+r.pay c.expand.band.probe) S) ∧
    ∀ i ≤ 5252, let b := advance^[i] (load c A (r::L) e S)
      b.parents = stack S ∧ b.kept = flatten rowWords A ∧ b.unread = flatten rowWords (r::L) ∧
      b.pc = i ∧ b.operands.length ≤ 54 ∧
      b.width ≤ 71+5*(A.length+(r::L).length)+saved S := by
  constructor
  · have hend : Bundle.code[Bundle.code.length]? = none := List.getElem?_eq_none le_rfl
    have eq := execute_prefix c A r L e S _ (List.prefix_refl _) _ (Bundle.run_spec c r)
    rw [show 5253 = Bundle.code.length + 1 by rw [Bundle.code_length],
      Function.iterate_succ_apply',eq]
    simp only [advance,load,row_cons,hend,Conflict.check,decide_eq_true_eq,Row.pay,Conflict.probe_eq]
  · intro i hi
    have hp := List.take_prefix i Bundle.code
    obtain ⟨t,he,ht⟩ := Bundle.prefix_spec (Bundle.input c r) _ hp
    have eq := execute_prefix c A r L e S _ hp t he
    rw [List.length_take,Bundle.code_length,min_eq_left hi] at eq
    rw [eq]
    simp only [load,width,ht,flatten_length,stack_length,true_and]
    omega

end Banks
end
end Lumii.PlaneCut.Control
