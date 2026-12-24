import Lumii.PlaneCut.Ram.Part.Transfer
import Lumii.PlaneCut.Ram.TapeSort.Order

/-!
Project keys while restoring the input rows on tape 2. After sorting,
copy the repeated prefix to two tapes, compacting the records to triples.
Then drain the repeated prefix and the whole run back to tape 0.
-/

namespace Lumii.PlaneCut.Ram.Pad
noncomputable section
open Input Rewrite Rewrite.Quad TapeSort

def key3 (k : Key) : Fin 3 → ℝ := ![k.1 0,k.1 1,k.2]

private theorem flat_empty {α : Type} (X : List α) :
    X.flatMap (fun _ => ([] : List ℝ)) = [] := List.flatMap_eq_nil_iff.mpr (by simp)

def project : Rule Unit :=
  ⟨1,0,5,0,.send () ⟨[.load 5],[.load 0,.load 1,.load 2,.zero,.zero,.zero],
    [],[.load 0,.load 1,.load 2,.load 3,.load 4]⟩⟩

theorem project_run (X : List Row) (s L A S : List ℝ) :
    (Part.pass project).Runs
      ⟨(X.length:ℝ)::s,L,(flatten rowWords X).reverse ++ A,S⟩
      ⟨s,flatten key6 (X.map Row.key) ++ L,A,flatten rowWords X ++ S⟩
      ((Part.pass project).size*(X.length+1))
      (21+16*X.length+s.length+L.length+A.length+S.length+(Part.pass project).size) := by
  let f : Row → Stacks := fun r => ⟨[],[],(List.ofFn (rowWords r)).reverse,[]⟩
  let g : Row → Stacks := fun r => ⟨[],List.ofFn (key6 r.key),[],List.ofFn (rowWords r)⟩
  have h : Part.Moves project f g := ⟨by intros; rfl,by intros; exact ⟨rfl,rfl,rfl,rfl⟩,
    by intros; rfl⟩
  have he : batch f X.reverse = ⟨[],[],(flatten rowWords X).reverse,[]⟩ := by
    simp only [f,batch,flat_empty,flatten,List.reverse_flatMap,Function.comp_def]
  have ht : batch g X = ⟨[],flatten key6 (X.map Row.key),[],flatten rowWords X⟩ := by
    simp only [g,batch,flat_empty,flatten,List.flatMap_map]
  have hr := Part.pass_run h X.reverse ⟨s,L,A,S⟩
  rw [List.reverse_reverse,List.length_reverse,he,ht] at hr
  refine hr.mono le_rfl ?_
  simp only [Quad.size,List.length_reverse,flatten_length,List.length_map,List.length_nil]; omega

def compact (copy : Bool) : Rule Unit :=
  let xyz : List (Expr 7) := [.load 1,.load 2,.load 3]
  ⟨1,6,0,0,.send () ⟨[.load 0],[],xyz,if copy then xyz else []⟩⟩

theorem compact_run (copy : Bool) (X : List Key) (s L A S : List ℝ) :
    let p := Part.pass (compact copy)
    let Y := flatten key3 X.reverse
    p.Runs ⟨(X.length:ℝ)::s,flatten key6 X ++ L,A,S⟩
      ⟨s,L,Y ++ A,if copy then Y ++ S else S⟩
      (p.size*(X.length+1)) (21+12*X.length+s.length+L.length+A.length+S.length+p.size) := by
  let f : Key → Stacks := fun k => ⟨[],List.ofFn (key6 k),[],[]⟩
  let g : Key → Stacks := fun k => ⟨[],[],List.ofFn (key3 k),if copy then List.ofFn (key3 k) else []⟩
  have h : Part.Moves (compact copy) f g := ⟨by intros; cases copy <;> rfl,
    by intros; exact ⟨rfl,rfl,rfl,rfl⟩,by intros; cases copy <;> rfl⟩
  have he : batch f X = ⟨[],flatten key6 X,[],[]⟩ := by
    simp only [f,batch,flat_empty,flatten]
  have ht : batch g X.reverse =
      ⟨[],[],flatten key3 X.reverse,if copy then flatten key3 X.reverse else []⟩ := by
    cases copy <;> simp only [g,batch,flat_empty,flatten,Bool.false_eq_true,ite_true,ite_false]
  have hr := Part.pass_run h X ⟨s,L,A,S⟩
  rw [he,ht] at hr
  cases copy <;> refine hr.mono le_rfl ?_ <;>
    simp only [Quad.size,List.length_reverse,flatten_length,List.length_nil,
      Bool.false_eq_true,ite_true,ite_false] <;> omega

def pour : Bool → Rule Unit
  | true => ⟨1,0,0,3,.send () ⟨[.load 3],[.load 2,.load 1,.load 0],[],[]⟩⟩
  | false => ⟨1,0,3,0,.send () ⟨[.load 3],[.load 2,.load 1,.load 0],[],[]⟩⟩

theorem pour_run (aux : Bool) (X : List Key) (s L A S : List ℝ) :
    let p := Part.pass (pour aux)
    let Y := flatten key3 X.reverse
    p.Runs ⟨(X.length:ℝ)::s,L,if aux then A else Y ++ A,if aux then Y ++ S else S⟩
      ⟨s,flatten key3 X ++ L,A,S⟩
      (p.size*(X.length+1)) (21+6*X.length+s.length+L.length+A.length+S.length+p.size) := by
  let f : Key → Stacks := fun k =>
    ⟨[],[],if aux then [] else List.ofFn (key3 k),if aux then List.ofFn (key3 k) else []⟩
  let g : Key → Stacks := fun k => ⟨[],List.ofFn (key3 k),[],[]⟩
  have h : Part.Moves (pour aux) f g := ⟨by intros; cases aux <;> rfl,
    by intros; cases aux <;> exact ⟨rfl,rfl,rfl,rfl⟩,by intros; cases aux <;> rfl⟩
  have he : batch f X.reverse =
      ⟨[],[],if aux then [] else flatten key3 X.reverse,if aux then flatten key3 X.reverse else []⟩ := by
    cases aux <;> simp only [f,batch,flat_empty,flatten,Bool.false_eq_true,ite_true,ite_false]
  have ht : batch g X = ⟨[],flatten key3 X,[],[]⟩ := by
    simp only [g,batch,flat_empty,flatten]
  have hr := Part.pass_run h X.reverse ⟨s,L,A,S⟩
  rw [List.reverse_reverse,List.length_reverse,he,ht] at hr
  cases aux <;> refine hr.mono le_rfl ?_ <;>
    simp only [Quad.size,List.length_reverse,flatten_length,List.length_nil,
      Bool.false_eq_true,ite_true,ite_false] <;> omega

end
end Lumii.PlaneCut.Ram.Pad
