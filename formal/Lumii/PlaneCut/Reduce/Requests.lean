import Lumii.PlaneCut.Reduce.Compress

/-! Record the arguments to mask enumeration in the order of the two passes. -/

namespace Lumii.PlaneCut.Reduce
noncomputable section
open scoped Classical
variable {K : Type*} {C : Catalogue K}

def Halver.mergeInputs (D : Halver C) (b : ℕ) : ℕ → List K → List (List K)
  | 0, _ => []
  | h+1, L => if h < b then [] else
      D.mergeInputs b h (L.take (2^h)) ++ D.mergeInputs b h (L.drop (2^h)) ++
        [D.merge b h (L.take (2^h)) ++ D.merge b h (L.drop (2^h))]

def Halver.trimInputs (D : Halver C) (a : ℕ) : ℕ → List K → List (List K)
  | 0, _ => []
  | h+1, L => if h < a then [] else L :: D.trimInputs a h (D.half L)

def Catalogue.requests [Listing K] (C : Catalogue K) (ρ : ℕ) (F : Finset K) : List (List K) :=
  let H := Nat.clog 2 F.card
  let b := C.mergeExp ρ H
  let S := C.halver.merge b H (pad F)
  C.halver.mergeInputs b H (pad F) ++
    C.halver.trimInputs (C.rootExp ρ) (min H b) S ++ [C.compress ρ F]

theorem Halver.mergeInputs_spec (D : Halver C) (b h : ℕ) (hb : C.limit ≤ 2^b)
    (L : List K) (hl : L.length = 2^h) :
    (D.mergeInputs b h L).length + (D.merge b h L).length ≤ L.length ∧
    ∀ M ∈ D.mergeInputs b h L, M.length ≤ 2 * 2^b := by
  induction h generalizing L with
  | zero => simp [Halver.mergeInputs, Halver.merge]
  | succ h ih =>
    by_cases hh : h < b
    · simp [Halver.mergeInputs, Halver.merge, hh]
    · have hp : 2^h ≤ L.length := by rw [hl, pow_succ]; omega
      have ht : (L.take (2^h)).length = 2^h := by simp [List.length_take, hp]
      have hd : (L.drop (2^h)).length = 2^h := by simp [List.length_drop, hl, pow_succ]; omega
      have it := ih (L.take (2^h)) ht
      have id := ih (L.drop (2^h)) hd
      have lt := (D.merge_spec b h hb _ ht).2.1
      have ld := (D.merge_spec b h hb _ hd).2.1
      have hm : min h b = b := Nat.min_eq_right (by omega)
      rw [hm] at lt ld
      let M := D.merge b h (L.take (2^h)) ++ D.merge b h (L.drop (2^h))
      have ml : M.length = 2 * 2^b := by simp [M, lt, ld, two_mul]
      have hlim : C.limit ≤ M.length := by rw [ml]; omega
      have hn := (D.spec M (2^b) ml hlim).2.1
      simp only [Halver.mergeInputs, Halver.merge, hh, ite_false, List.length_append,
        List.length_cons, List.length_nil, List.mem_append, List.mem_cons, List.not_mem_nil,
        or_false]
      constructor
      · change (D.mergeInputs b h (L.take (2^h))).length +
          (D.mergeInputs b h (L.drop (2^h))).length + 1 + (D.half M).length ≤ L.length
        have pp : 0 < 2^b := by positivity
        omega
      · intro X hx
        rcases hx with (hx | hx) | hx
        · exact it.2 X hx
        · exact id.2 X hx
        · subst X; exact le_of_eq ml

theorem Halver.trimInputs_spec (D : Halver C) (a h b : ℕ) (ha : C.limit ≤ 2^a)
    (hhb : h ≤ b) (L : List K) (hl : L.length = 2^h) :
    (D.trimInputs a h L).length + (D.trim a h L).length ≤ L.length ∧
    ∀ M ∈ D.trimInputs a h L, M.length ≤ 2 * 2^b := by
  induction h generalizing L with
  | zero => simp [Halver.trimInputs, Halver.trim]
  | succ h ih =>
    by_cases hh : h < a
    · simp [Halver.trimInputs, Halver.trim, hh]
    · have hlen : L.length = 2 * 2^h := by rw [hl, pow_succ]; ring
      have hlim : C.limit ≤ L.length := by
        rw [hl]; exact ha.trans (Nat.pow_le_pow_right (by decide) (by omega))
      have hn := (D.spec L (2^h) hlen hlim).2.1
      have it := ih (by omega) (D.half L) hn
      simp only [Halver.trimInputs, Halver.trim, hh, ite_false, List.length_cons, List.mem_cons]
      constructor
      · have pp : 0 < 2^h := by positivity
        omega
      · intro M hm
        rcases hm with rfl | hm
        · rw [hl]
          have := Nat.pow_le_pow_right (by decide : 0 < 2) hhb
          omega
        · exact it.2 M hm

theorem Catalogue.requests_spec [Listing K] (C : Catalogue K) (ρ : ℕ) (hr : 0 < ρ)
    (F : Finset K) (hf : F.Nonempty) :
    (C.requests ρ F).length < 2 * F.card ∧
    ∀ L ∈ C.requests ρ F, L.length ≤ 2 * 2 ^ C.mergeExp ρ (Nat.clog 2 F.card) := by
  let H := Nat.clog 2 F.card
  let b := C.mergeExp ρ H
  let S := C.halver.merge b H (pad F)
  obtain ⟨ha, _, hab, _, _⟩ := C.capacity_spec ρ H hr
  have hp := pad_spec F hf
  have mi := C.halver.mergeInputs_spec b H (ha.trans hab) (pad F) hp.1
  have ms := C.halver.merge_spec b H (ha.trans hab) (pad F) hp.1
  have ti := C.halver.trimInputs_spec (C.rootExp ρ) (min H b) b ha (min_le_right _ _) S ms.2.1
  have ts := C.halver.trim_spec (C.rootExp ρ) (min H b) ha S ms.2.1
  have sl : S.length = (C.halver.merge b H (pad F)).length := rfl
  have pos : 0 < (C.halver.trim (C.rootExp ρ) (min H b) S).length := by rw [ts.2.1]; positivity
  have last : (C.compress ρ F).length ≤ 2 * 2^b := by
    change (C.halver.trim (C.rootExp ρ) (min H b) S).length ≤ _
    rw [ts.2.1]
    have hb' : min (min H b) (C.rootExp ρ) ≤ b := (min_le_left _ _).trans (min_le_right _ _)
    have := Nat.pow_le_pow_right (by decide : 0 < 2) hb'
    omega
  simp only [Catalogue.requests, List.length_append, List.length_cons, List.length_nil,
    List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · change (C.halver.mergeInputs b H (pad F)).length +
      (C.halver.trimInputs (C.rootExp ρ) (min H b) S).length + 1 < 2 * F.card
    omega
  · intro L hL
    rcases hL with (hL | hL) | hL
    · exact mi.2 L hL
    · exact ti.2 L hL
    · subst L; exact last

end
end Lumii.PlaneCut.Reduce
