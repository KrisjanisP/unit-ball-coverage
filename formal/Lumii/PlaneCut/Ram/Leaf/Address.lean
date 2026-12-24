import Lumii.PlaneCut.Ram.Leaf.Circuit
import Lumii.PlaneCut.Ram.Leaf.Pack

/-!
The circuit for a given row count uses fixed indices in the packed
leaf tape. These indices depend only on the count.
-/

namespace Lumii.PlaneCut.Ram.Leaf
noncomputable section
open Input Direct

def array {n : ℕ} (L : List ℝ) (h : L.length = n) : Fin n → ℝ :=
  fun i => L[i.val]'(by omega)

theorem array_eq {n : ℕ} {L K : List ℝ} (h : L.length = n) (g : K.length = n)
    (e : L = K) : array L h = array K g := by
  subst K; rfl

def wires (n j : ℕ) : (k : ℕ) → j+5*k ≤ n → List (Wire n)
  | 0, _ => []
  | k+1, h => (fun i => .load ⟨j+i.val,by omega⟩) :: wires n (j+5) k (by omega)

theorem wires_eq {n : ℕ} (L : List Row) (P : List ℝ)
    (h : (P ++ flatten rowWords L).length = n) (hj : P.length+5*L.length ≤ n) :
    (wires n P.length L.length hj).map (decode (array _ h)) = L := by
  induction L generalizing P with
  | nil => rfl
  | cons r L ih =>
    let A := List.ofFn (rowWords r)
    let T := flatten rowWords L
    have hlen : A.length = 5 := List.length_ofFn
    have he : flatten rowWords (r::L) = A ++ T := rfl
    have hf : (P ++ A).length = P.length + 5 := by rw [List.length_append,hlen]
    simp only [List.length_cons] at hj ⊢
    rw [wires,List.map_cons,List.cons.injEq]
    constructor
    · have hget (i : Fin 5) : array _ h ⟨P.length+i.val,by omega⟩ = rowWords r i := by
        simp only [array]
        rw [List.getElem_append_right (by omega)]
        simp only [Nat.add_sub_cancel_left]
        change (A ++ T)[i.val]'(by rw [List.length_append,hlen]; omega) = _
        rw [List.getElem_append_left (by omega)]
        exact List.getElem_ofFn ..
      apply rowWords_injective
      funext i; fin_cases i <;> first | exact hget 0 | exact hget 1 | exact hget 2
                                      | exact hget 3 | exact hget 4
    · have ht : (P ++ A ++ flatten rowWords L).length = n := by
        rw [List.append_assoc]; exact h
      have hv := array_eq h ht (by rw [he,List.append_assoc])
      rw [hv]
      have hh := ih (P ++ A) ht (by omega)
      simpa only [hf] using hh

def cell (k : ℕ) (i : Fin 10) : Expr (14+5*k) := .load ⟨4+i.val,by omega⟩

def incumbent (k : ℕ) : Result (14+5*k) :=
  ⟨.load ⟨1,by omega⟩,.load ⟨2,by omega⟩,.load ⟨3,by omega⟩⟩

def solve (k : ℕ) : Result (14+5*k) :=
  circuit (wires _ 14 k le_rfl) (cell k) (.load ⟨0,by omega⟩) (incumbent k)

theorem solve_eq (D : Block) (c : Cell) (b : ℝ) (r : Answer) :
    (solve D.data.length).eval (array _ (tape_length D c b r)) = (D.leaf c.expand b r).1 := by
  let P := b :: (Dfs.ans r ++ List.ofFn (cellWords c))
  have hl : P.length = 14 := by simp [P,Dfs.ans]
  have ht : tape D c b r = P ++ flatten rowWords D.data := by
    simp only [tape,P,List.cons_append,List.append_assoc]
  apply circuit_eq
  · have he := tape_length D c b r
    rw [ht] at he
    have hw := wires_eq D.data P he (by omega)
    rw [array_eq (tape_length D c b r) he ht]
    simpa only [hl] using hw
  · intro j; fin_cases j <;> rfl
  · rfl
  · exact Prod.ext ((plane_eq_iff _ _).mpr ⟨rfl,rfl⟩) rfl

end
end Lumii.PlaneCut.Ram.Leaf
