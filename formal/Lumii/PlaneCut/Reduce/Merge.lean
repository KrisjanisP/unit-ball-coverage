import Lumii.PlaneCut.Reduce.Catalogue

/-! Equal lengths on both sides make errors average, rather than add. -/

namespace Lumii.PlaneCut.Reduce
noncomputable section
open scoped Classical
variable {K : Type*} {C : Catalogue K}

def Halver.merge (D : Halver C) (b : ℕ) : ℕ → List K → List K
  | 0, L => L
  | h+1, L => if h < b then L else
      D.half (D.merge b h (L.take (2^h)) ++ D.merge b h (L.drop (2^h)))

theorem Halver.merge_spec (D : Halver C) (b h : ℕ) (hb : C.limit ≤ 2^b)
    (L : List K) (hl : L.length = 2^h) :
    (D.merge b h L).Sublist L ∧ (D.merge b h L).length = 2^min h b ∧
    ∀ E, C.query E → |freq (D.merge b h L) E - freq L E| ≤ (h : ℝ) * err (2^b) := by
  induction h generalizing L with
  | zero =>
      simpa [Halver.merge] using hl
  | succ h ih =>
      by_cases hh : h < b
      · have hm : min (h+1) b = h+1 := Nat.min_eq_left (by omega)
        simp only [Halver.merge, ite_eq_left hh, List.Sublist.refl, true_and, hm, hl,
          sub_self, abs_zero]
        intro E hE
        exact mul_nonneg (by positivity) (err_nonneg _)
      · have bh : b ≤ h := by omega
        have hm : min h b = b := Nat.min_eq_right bh
        have hm' : min (h+1) b = b := Nat.min_eq_right (by omega)
        have hp : 2^h ≤ L.length := by rw [hl, pow_succ]; omega
        have ht : (L.take (2^h)).length = 2^h := by simp [List.length_take, hp]
        have hd : (L.drop (2^h)).length = 2^h := by
          simp [List.length_drop, hl, pow_succ]; omega
        obtain ⟨st, lt, et⟩ := ih (L.take (2^h)) ht
        obtain ⟨sd, ld, ed⟩ := ih (L.drop (2^h)) hd
        rw [hm] at lt ld
        let M := D.merge b h (L.take (2^h)) ++ D.merge b h (L.drop (2^h))
        have ml : M.length = 2 * 2^b := by simp [M, lt, ld, two_mul]
        have mc : C.limit ≤ M.length := by rw [ml]; omega
        obtain ⟨sm, lm, em⟩ := D.spec M (2^b) ml mc
        have sl : M.Sublist L := by
          have s := st.append sd
          simpa [M] using s.trans (by simp : (L.take (2^h) ++ L.drop (2^h)).Sublist L)
        have ea : err M.length ≤ err (2^b) := by
          apply err_anti (by positivity)
          rw [ml]; omega
        rw [Halver.merge, ite_eq_right hh]
        change (D.half M).Sublist L ∧ (D.half M).length = 2^min (h+1) b ∧ _
        refine ⟨sm.trans sl, by simpa [hm'] using lm, ?_⟩
        intro E hE
        obtain ⟨le₁, ge₁⟩ := abs_le.mp (et E hE)
        obtain ⟨le₂, ge₂⟩ := abs_le.mp (ed E hE)
        have e3 := em E hE
        have fm : freq M E = (freq (D.merge b h (L.take (2^h))) E + freq (D.merge b h (L.drop (2^h))) E) / 2 := by
          exact freq_append _ _ (by rw [lt, ld]) E
        have fl : freq L E = (freq (L.take (2^h)) E + freq (L.drop (2^h)) E) / 2 := by
          conv_lhs => rw [← List.take_append_drop (2^h) L]
          exact freq_append _ _ (by rw [ht, hd]) E
        have mid : |freq M E - freq L E| ≤ (h : ℝ) * err (2^b) := by
          rw [fm, fl]
          exact abs_le.mpr ⟨by linarith, by linarith⟩
        apply (abs_sub_le _ (freq M E) _).trans
        push_cast
        linarith

end
end Lumii.PlaneCut.Reduce
