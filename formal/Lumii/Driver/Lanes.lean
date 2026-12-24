import Lumii.Driver.StepPlan

/-!
Four top indices and one word array. Slot j from the bottom in
lane a has address 4*j + number a. The functions that decode an
array to lists are for the representation proof only. Popping
changes a top index; no step clears the vacated words.
-/

open Lumii.PlaneCut.Ram.Scan

namespace Lumii.Driver.Addressed
noncomputable section

def number : Lane → ℕ
  | none => 0
  | some i => i.val + 1

def cell (a : Lane) (j : ℕ) := 4 * j + number a

theorem cell_lt {j b : ℕ} (a : Lane) (h : j < b) : cell a j < 4*b := by
  cases a <;> simp only [cell,number] <;> omega

theorem cell_eq (a b : Lane) (j k : ℕ) :
    cell a j = cell b k ↔ a = b ∧ j = k := by
  cases a <;> cases b <;> simp [cell,number,Fin.ext_iff] <;> omega

structure Bank where
  top : Lane → ℕ
  mem : ℕ → ℝ

namespace Bank

def unpack (h : Bank) (a : Lane) :=
  (List.range (h.top a)).reverse.map (fun i => h.mem (cell a i))

@[simp] theorem unpack_length (h : Bank) (a : Lane) :
    (h.unpack a).length = h.top a := by simp [unpack]

/-- Lay out the input. The contents of unused addresses are immaterial.
The quotient and remainder are only used to describe this initial image;
all accesses during computation use `cell`. -/
def pack (L : Lane → List ℝ) (unused : ℕ → ℝ) : Bank where
  top a := (L a).length
  mem i :=
    let a : Lane := if hi : 0 < i%4 then some ⟨i%4-1,by omega⟩ else none
    ((L a).reverse[i/4]?).getD (unused i)

theorem unpack_pack (L : Lane → List ℝ) (unused : ℕ → ℝ) :
    (pack L unused).unpack = L := by
  have val (a : Lane) (j : ℕ) :
      (pack L unused).mem (cell a j) =
        ((L a).reverse[j]?).getD (unused (cell a j)) := by
    have hdiv : cell a j / 4 = j := by cases a <;> simp only [cell,number] <;> omega
    have hmod : cell a j % 4 = number a := by cases a <;> simp only [cell,number] <;> omega
    simp only [pack,hdiv,hmod]
    cases a with
    | none => simp [number]
    | some a => simp [number]
  funext a
  apply List.ext_getElem
  · simp [pack]
  · intro j hj hj'
    simp only [unpack,List.getElem_map,List.getElem_reverse,List.length_range,
      List.getElem_range,val]
    simp [pack,show (L a).length - 1 - j < (L a).length by omega,
      List.getElem_reverse,show (L a).length - 1 - ((L a).length - 1 - j) = j by omega]

def addresses (h : Bank) (a : Lane) (k : ℕ) : List ℕ :=
  (List.range k).map (fun j => cell a (h.top a - 1 - j))

theorem read_top (h : Bank) (a : Lane) {k : ℕ} (hk : k ≤ h.top a) :
    (h.addresses a k).map h.mem = (h.unpack a).take k := by
  apply List.ext_getElem
  · simp [addresses,hk]
  · intro j hj hj'
    simp only [addresses,unpack,List.getElem_map,List.getElem_take,List.getElem_reverse,
      List.length_range,List.getElem_range]

def pop (h : Bank) (a : Lane) (k : ℕ) : Bank :=
  {h with top := Function.update h.top a (h.top a - k)}

theorem unpack_pop (h : Bank) (a : Lane) (k : ℕ) :
    (h.pop a k).unpack = Function.update h.unpack a ((h.unpack a).drop k) := by
  funext b
  by_cases hab : b = a
  · subst b
    simp only [pop,unpack,Function.update_self,← List.map_drop,List.drop_reverse,
      List.length_range,List.take_range,Nat.min_eq_left (Nat.sub_le _ _)]
  · simp only [pop,unpack,Function.update_of_ne hab]

def write (h : Bank) : Output → Option (ℕ × ℝ)
  | none => none
  | some (a,v) => some (cell a (h.top a),v)

def push (h : Bank) (out : Output) : Bank :=
  let t := match out with
    | none => h.top
    | some (a,_) => Function.update h.top a (h.top a + 1)
  let m := match h.write out with
    | none => h.mem
    | some (i,v) => Function.update h.mem i v
  ⟨t,m⟩

theorem unpack_push (h : Bank) (out : Output) :
    (h.push out).unpack = insert h.unpack out := by
  rcases out with _ | ⟨a,v⟩
  · rfl
  have old (b : Lane) :
      (List.range (h.top b)).reverse.map
        (fun j => Function.update h.mem (cell a (h.top a)) v (cell b j)) = h.unpack b := by
    apply List.map_congr_left
    intro j hj
    have lt := List.mem_range.mp (List.mem_reverse.mp hj)
    apply Function.update_of_ne
    rw [ne_eq,cell_eq]
    rintro ⟨rfl,he⟩
    omega
  funext b
  by_cases hb : b = a
  · subst b
    simp only [push,write,insert,unpack,Function.update_self,List.range_succ,
      List.reverse_append,List.reverse_singleton,List.singleton_append,List.map_cons]
    exact congrArg (List.cons v) (old a)
  · simp only [push,write,insert,unpack,Function.update_of_ne hb]
    exact old b

end Bank
end
end Lumii.Driver.Addressed
