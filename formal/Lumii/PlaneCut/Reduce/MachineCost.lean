import Lumii.PlaneCut.Reduce.Machine

/-! Pay for block splitting at every merge level and for the table
program at each merge, trim and final request. -/

namespace Lumii.PlaneCut.Reduce.Machine
noncomputable section
open scoped Classical
variable {K : Type} {C : Catalogue K} (M : Machine C)

def power := 4*(C.h+M.deg)+1
def timeFactor (ρ : ℕ) : ℝ := 40 + M.coeff * (2 * C.factor ρ M.deg)
def spaceFactor (ρ : ℕ) : ℝ := 28 + M.coeff * C.liveFactor ρ M.deg

theorem time_nonneg (ρ : ℕ) : 0 ≤ M.timeFactor ρ := by
  have := C.factor_nonneg ρ M.deg
  unfold timeFactor
  positivity

theorem space_nonneg (ρ : ℕ) : 0 ≤ M.spaceFactor ρ := by
  have := C.live_nonneg ρ M.deg
  unfold spaceFactor
  positivity

theorem rate_eq (L : List K) :
    (M.rate L : ℝ) = M.coeff * C.volume M.deg L := by
  simp [rate,Catalogue.volume]

variable [Listing K]

theorem sum_eq (ρ : ℕ) (F : Finset K) (hf : F.Nonempty) :
    (((C.requests ρ F).map M.rate).sum : ℝ) = M.coeff * C.total ρ M.deg F := by
  rw [Catalogue.total,ite_eq_left hf,Nat.cast_list_sum,List.map_map,← List.sum_map_mul_left]
  exact congrArg List.sum (List.map_congr_left (fun x _ => M.rate_eq x))

theorem largest_le (ρ : ℕ) (F : Finset K) (hf : F.Nonempty) :
    (M.largest ρ F : ℝ) ≤ M.coeff * C.reserve ρ M.deg F := by
  let V := insert 0 (((C.requests ρ F).map (C.volume M.deg)).toFinset)
  have hn : V.Nonempty := ⟨0,Finset.mem_insert_self _ _⟩
  have h : (M.largest ρ F : ℝ) ≤ M.coeff * V.max' hn := by
    have ht : M.largest ρ F ∈ insert 0 (((C.requests ρ F).map M.rate).toFinset) :=
      Finset.max'_mem _ _
    rcases Finset.mem_insert.mp ht with hz | ht
    · rw [hz,Nat.cast_zero]
      exact mul_nonneg (by positivity) (Finset.le_max' V _ (Finset.mem_insert_self _ _))
    obtain ⟨L,hl,he⟩ := List.mem_map.mp (List.mem_toFinset.mp ht)
    rw [← he,M.rate_eq]
    exact mul_le_mul_of_nonneg_left (Finset.le_max' V _
      (Finset.mem_insert_of_mem (List.mem_toFinset.mpr (List.mem_map_of_mem hl)))) (by positivity)
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [Catalogue.reserve,ite_eq_left hf]
  exact le_add_of_nonneg_left (by positivity)

theorem charges (ρ : ℕ) (hr : 0 < ρ) (F : Finset K) (hf : F.Nonempty) :
    ((M.run ρ F).spent : ℝ) ≤ M.timeFactor ρ * ((F.card : ℝ)+1) * logs F.card ^ M.power ∧
    ((M.run ρ F).space : ℝ) ≤ M.spaceFactor ρ * (1+(F.card : ℝ)) := by
  obtain ⟨_,_,ht,hp⟩ := M.run_spec ρ F hf
  have hlen : ((pad F).length : ℝ) ≤ 2*((F.card : ℝ)+1) := by
    have h : ((pad F).length : ℝ) ≤ 2*F.card := by exact_mod_cast (pad_spec F hf).2.1.le
    linarith
  constructor
  · have hlo := logs_one F.card
    have hw : (Nat.clog 2 F.card : ℝ) + 1 ≤ 2*logs F.card ^ M.power :=
      (height_le _ hf.card_pos).trans (mul_le_mul_of_nonneg_left
        (le_self_pow₀ hlo (by unfold power; omega)) (by norm_num))
    have hpre : (10 : ℝ) * ((Nat.clog 2 F.card : ℝ)+1) * (pad F).length ≤
        40 * ((F.card : ℝ)+1) * logs F.card ^ M.power := by
      have h := mul_le_mul (mul_le_mul_of_nonneg_left hw (show (0:ℝ) ≤ 10 by norm_num))
        hlen (by positivity) (by have := zero_le_one.trans hlo; positivity)
      exact h.trans_eq (by ring)
    have hn := C.factor_nonneg ρ M.deg
    have hpost := (C.total_le ρ M.deg hr F).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hlo (show 4*(C.h+M.deg) ≤ M.power by unfold power; omega))
      (by positivity))
    have h : ((M.run ρ F).spent : ℝ) ≤ 10 * ((Nat.clog 2 F.card : ℝ)+1) * (pad F).length +
        ((C.requests ρ F).map M.rate).sum := by exact_mod_cast ht
    rw [M.sum_eq ρ F hf] at h
    refine h.trans ((add_le_add hpre (mul_le_mul_of_nonneg_left hpost
      (Nat.cast_nonneg (α := ℝ) M.coeff))).trans_eq ?_)
    unfold timeFactor
    ring
  · have h : ((M.run ρ F).space : ℝ) ≤ 14 * (pad F).length + (M.largest ρ F : ℝ) := by
      exact_mod_cast hp
    have hb := (M.largest_le ρ F hf).trans
      (mul_le_mul_of_nonneg_left (C.reserve_le ρ M.deg hr F) (by positivity))
    unfold spaceFactor
    linarith

end
end Lumii.PlaneCut.Reduce.Machine
