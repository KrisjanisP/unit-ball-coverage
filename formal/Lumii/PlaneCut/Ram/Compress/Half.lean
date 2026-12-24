import Lumii.PlaneCut.Ram.Pad
import Lumii.PlaneCut.Reduce.Machine

/-!
One request of the paired halver. Its two inputs are equal-size
summaries. The saved row tape and other subtrees are arbitrary suffixes.
The reserve for this one request may include its entire work charge.
-/

namespace Lumii.PlaneCut.Ram.Compress
noncomputable section
open Input Rewrite Pad

variable {C : Reduce.Catalogue Key}

def Halves (M : Reduce.Machine C) (p : Part) (c : ℕ) :=
  ∀ (X : List Key) (m : ℕ), X.length = 2*m → 0 < m → C.limit ≤ m →
    ∀ (s L A S : List ℝ),
    let r := M.half X
    p.Runs ⟨(X.length:ℝ)::s,flatten key3 X ++ L,A,S⟩
      ⟨s,flatten key3 r.1 ++ L,A,S⟩ (c*r.2)
      (c*r.2+3*X.length+s.length+L.length+A.length+S.length)

theorem half_length (M : Reduce.Machine C) (X : List Key) (m : ℕ)
    (hx : X.length = 2*m) (hm : C.limit ≤ m) : (M.half X).1.length = m := by
  rw [M.same]
  exact (C.halver.spec X m hx (by omega)).2.1

theorem merge_length (M : Reduce.Machine C) (b h : ℕ) (hb : C.limit ≤ 2^b)
    (X : List Key) (hx : X.length = 2^h) :
    (M.merge b h X).out.length = 2^min h b := by
  have hr (Y : List Key) (hy : Y ∈ C.halver.mergeInputs b h X) :
      M.rate Y ≤ ((C.halver.mergeInputs b h X).map M.rate).sum :=
    List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem hy)
  rw [(M.merge_spec b h X hx _ hr).1]
  exact (C.halver.merge_spec b h hb X hx).2.1

end
end Lumii.PlaneCut.Ram.Compress
