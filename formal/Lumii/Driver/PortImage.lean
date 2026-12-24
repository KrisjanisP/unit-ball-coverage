import Lumii.Driver.Port

/-! Every store of width at most `b` has a representation in `4*b`
cells. The initial layout leaves arbitrary values in unused cells. -/

namespace Lumii.Driver.Addressed.Port

open Lumii.PlaneCut.Ram.Scan

theorem image_extend {b : ℕ} (x : Port b) (h : x.ctl.buf = []) :
    image b x.extend [] = x := by
  rcases x with ⟨⟨pc,reg,top,buf⟩,mem⟩
  change buf = [] at h
  subst buf
  simp [image, extend]

theorem decode_image {b : ℕ} (x : State) (hx : x.Fits b) (l : List ℝ) :
    (image b x l).extend.decode = x.decode := by
  have hp : (image b x l).extend.bank.unpack = x.bank.unpack := by
    funext a
    change (List.range (x.bank.top a)).reverse.map _ =
      (List.range (x.bank.top a)).reverse.map _
    apply List.map_congr_left
    intro j hj
    have h := active_lt x hx a (List.mem_range.mp (List.mem_reverse.mp hj))
    simp [image, extend, h]
  exact congrArg (Logical.mk x.pc x.reg) hp

theorem image_represents {b : ℕ} {x : State} {y : Mem} (hx : x.Fits b)
    (hy : x.decode = view y) : (image b x []).Represents y :=
  ⟨rfl, hx, (decode_image x hx []).trans hy⟩

theorem load_represents {b : ℕ} (y : Mem) (hy : y.width ≤ b) (unused : ℕ → ℝ) :
    (image b (load y unused) []).Represents y :=
  image_represents (fits_width (decode_load y unused) hy) (decode_load y unused)

theorem load_image_mem_unused {b : ℕ} (y : Mem) (unused : ℕ → ℝ) (i : Fin (4*b))
    (hi : ∀ a j, cell a j = i.val → (load y unused).bank.top a ≤ j) :
    (image b (load y unused) []).mem i = unused i.val := by
  let a : Lane :=
    if h : 0 < i.val % 4 then some ⟨i.val % 4 - 1, by omega⟩ else none
  have ha : cell a (i.val / 4) = i.val := by
    by_cases h : 0 < i.val % 4
    · simp only [a, dite_eq_left h, cell, number]
      omega
    · simp only [a, dite_eq_right h, cell, number]
      omega
  have hj : ((view y).piles a).reverse.length ≤ i.val / 4 := by
    rw [List.length_reverse]
    exact hi a (i.val / 4) ha
  change (((view y).piles a).reverse[i.val / 4]?).getD (unused i.val) = unused i.val
  rw [List.getElem?_eq_none hj]
  rfl

end Lumii.Driver.Addressed.Port
