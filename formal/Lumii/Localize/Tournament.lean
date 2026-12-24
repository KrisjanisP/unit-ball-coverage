import Lumii.Localize.Windows

/-!
Merge sorted streams online. A leaf denotes a cursor into a shared input
list. Internal nodes cache one winner. The full pending sequence `menu`
specifies the result of repeated pops and is never needed by `erase`.
The resource measures here count nodes and path visits.
-/

namespace Lumii.Localize.Tournament
noncomputable section
open scoped Classical

inductive Tree (I : Type) where
  | leaf (run : List I)
  | branch (top : Option I) (left right : Tree I)

variable {I : Type} (v : I → ℝ)

def useLeft : Option I → Option I → Bool
  | none, _ => false
  | some _, none => true
  | some a, some b => decide (v a ≤ v b)

def peek : Tree I → Option I
  | .leaf s => s.head?
  | .branch x _ _ => x

def pair (l r : Tree I) :=
  Tree.branch (if useLeft v (peek l) (peek r) then peek l else peek r) l r

def erase : Tree I → Tree I
  | .leaf s => .leaf s.tail
  | .branch _ l r =>
    if useLeft v (peek l) (peek r) then pair v (erase l) r else pair v l (erase r)

def visits : Tree I → ℕ
  | .leaf _ => 1
  | .branch _ l r =>
    1 + if useLeft v (peek l) (peek r) then visits l else visits r

def nodes : Tree I → ℕ
  | .leaf _ => 1
  | .branch _ l r => 1 + nodes l + nodes r

def height : Tree I → ℕ
  | .leaf _ => 0
  | .branch _ l r => max (height l) (height r) + 1

def menu : Tree I → List I
  | .leaf s => s
  | .branch _ l r => (menu l).merge (menu r) (fun x y => decide (v x ≤ v y))

def Valid : Tree I → Prop
  | .leaf _ => True
  | .branch x l r => Valid l ∧ Valid r ∧ x = (menu v (.branch x l r)).head?

theorem peek_valid {t : Tree I} (h : Valid v t) : peek t = (menu v t).head? := by
  cases t with
  | leaf => rfl
  | branch => exact h.2.2

private theorem split_merge (L R : List I) :
    let b := useLeft v L.head? R.head?
    let le := fun x y => decide (v x ≤ v y)
    (L.merge R le).head? = (if b then L.head? else R.head?) ∧
      (L.merge R le).tail = (if b then L.tail.merge R le else L.merge R.tail le) := by
  cases L with
  | nil => simp [useLeft]
  | cons x L =>
    cases R with
    | nil =>
      have h (S : List I) : S.merge [] (fun x y => decide (v x ≤ v y)) = S := by
        cases S <;> simp
      simp [useLeft,h]
    | cons y R =>
      by_cases h : v x ≤ v y <;> simp only [List.merge.eq_3, List.head?, useLeft,
        decide_eq_true_eq, h, ite_true, ite_false, List.tail_cons, and_self]

theorem pair_valid {l r : Tree I} (hl : Valid v l) (hr : Valid v r) :
    Valid v (pair v l r) := by
  refine ⟨hl,hr,?_⟩
  simp only [peek_valid v hl, peek_valid v hr, menu]
  exact (split_merge v (menu v l) (menu v r)).1.symm

theorem pop (t : Tree I) (h : Valid v t) :
    Valid v (erase v t) ∧ menu v (erase v t) = (menu v t).tail ∧
    height (erase v t) = height t ∧ nodes (erase v t) = nodes t ∧
    visits v t ≤ height t + 1 := by
  induction t with
  | leaf => exact ⟨trivial,rfl,rfl,rfl,le_refl _⟩
  | branch x l r il ir =>
    obtain ⟨hl,hr,_⟩ := h
    obtain ⟨vl,ml,dl,nl,pl⟩ := il hl
    obtain ⟨vr,mr,dr,nr,pr⟩ := ir hr
    rw [erase,visits,height,nodes,menu,(split_merge v (menu v l) (menu v r)).2,
      ← peek_valid v hl, ← peek_valid v hr]
    split
    · refine ⟨pair_valid v vl hr,?_,?_,?_,by omega⟩ <;> simp [pair,menu,ml,height,dl,nodes,nl]
    · refine ⟨pair_valid v hl vr,?_,?_,?_,by omega⟩ <;> simp [pair,menu,mr,height,dr,nodes,nr]

/-- Specifying the output one element at a time avoids using the size
of a stream to decide when to stop. -/
inductive Reads (v : I → ℝ) : Tree I → List I → ℕ → Prop where
  | done {t} (he : peek t = none) : Reads v t [] 0
  | step {t i L k} (he : peek t = some i) (hs : Reads v (erase v t) L k) :
    Reads v t (i :: L) (visits v t + k)

theorem drains (t : Tree I) (h : Valid v t) :
    ∃ k, Reads v t (menu v t) k ∧ k ≤ (height t + 1) * (menu v t).length := by
  generalize he : menu v t = L
  induction L generalizing t with
  | nil =>
    exact ⟨0,.done ((peek_valid v h).trans (by rw [he]; rfl)),Nat.zero_le _⟩
  | cons a L ih =>
    obtain ⟨hv,hm,hd,_,hp⟩ := pop v t h
    rw [he,List.tail_cons] at hm
    obtain ⟨k,hk,hb⟩ := ih _ hv hm
    rw [hd] at hb
    refine ⟨_,.step ((peek_valid v h).trans (by rw [he]; rfl)) hk,?_⟩
    rw [List.length_cons, Nat.mul_succ]
    omega

end
end Lumii.Localize.Tournament
