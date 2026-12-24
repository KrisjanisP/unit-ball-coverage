import Lumii.Driver.Matching
import Lumii.Driver.Lookup
import Lumii.Driver.Tabulate

/-! Recover the original target labels at a supplied translation. -/

open Lumii.SphereChart

namespace Lumii.Driver.Consensus
noncomputable section
open scoped BigOperators Classical

def partner {n : ℕ} (p q : Fin n → Space) (t : Space) (i : Fin n) : ℝ :=
  ∑ j : Fin n, if ‖p i + t - q j‖ ≤ 1 then (j.val:ℝ) + 1 else 0

theorem partner_spec {n : ℕ} {p q : Fin n → Space} {t : Space}
    (h : MatchingAt p q t (contacts p q t)) (i : Fin n) :
    (partner p q t i = 0 ↔ ∀ j, (i,j) ∉ contacts p q t) ∧
      ∀ j, partner p q t i = (j.val:ℝ) + 1 ↔ (i,j) ∈ contacts p q t := by
  have hit {j : Fin n} (hj : (i,j) ∈ contacts p q t) :
      partner p q t i = (j.val:ℝ) + 1 := by
    unfold partner
    rw [Finset.sum_eq_single j]
    · exact ite_eq_left ((mem_contacts p q t (i,j)).mp hj)
    · intro k _ hkj
      apply ite_eq_right
      intro hk
      exact hkj (congrArg Prod.snd
        (h.1 ((mem_contacts p q t (i,k)).mpr hk) hj rfl))
    · simp
  by_cases hex : ∃ j, (i,j) ∈ contacts p q t
  · obtain ⟨j,hj⟩ := hex
    constructor
    · rw [hit hj]
      have hpos : (0 : ℝ) < (j.val : ℝ) + 1 := by positivity
      exact iff_of_false hpos.ne' (fun hn => hn j hj)
    · intro k
      refine ⟨?_, hit⟩
      intro he
      have hcast : (j.val : ℝ) = (k.val : ℝ) := add_right_cancel ((hit hj).symm.trans he)
      have hfin : j = k := Fin.ext (by exact_mod_cast hcast)
      exact hfin ▸ hj
  · have hn (j : Fin n) : (i,j) ∉ contacts p q t := fun hj => hex ⟨j,hj⟩
    have hz : partner p q t i = 0 := by
      exact Finset.sum_eq_zero fun j _ =>
        ite_eq_right (fun hj => hn j ((mem_contacts p q t (i,j)).mpr hj))
    rw [hz]
    refine ⟨iff_of_true rfl hn, fun j => iff_of_false ?_ (hn j)⟩
    exact (by positivity : (0 : ℝ) < (j.val : ℝ) + 1).ne

theorem partner_table {X : Type} {n : X → ℕ}
    (p q : (x : X) → Fin (n x) → Space) (z : X → Space × ℝ) :
    Flow 2 n (layout z (tape (order n) (fun x i => ((p x i, q x i), (i.val:ℝ)))))
      (fun x s => ⟨words (z x) ++ s, (List.finRange (n x)).map (partner (p x) (q x) (z x).1),
        [], []⟩) := by
  let Z := Σ x, Fin (n x)
  let a (u : Z) := (z u.1, (u.2.val : ℝ))
  let v (u : Z) (j : Fin (n u.1)) := (p u.1 j,q u.1 j)
  let b (x : X) (j : Fin (n x)) := ((p x j,q x j),(j.val : ℝ))
  let c (x : X) := partner (p x) (q x) (z x).1
  let w (u : Z) := (a u, v u u.2)
  -- Fetch the source once, then sum the labels of its contacts in one scan.
  have source : Computes 1 a (fun u : Z => tape (order n) b u.1) (fun u => v u u.2) :=
    lookup (n := fun u : Z => n u.1) (b := v)
      ((Circuit.vzero a 3).pair (Circuit.vzero a 3)) (fun u => u.2) (Circuit.refl a).snd
  let f (u : Z) (j : Fin (n u.1)) : ℝ :=
    if ‖p u.1 u.2 + (z u.1).1 - q u.1 j‖ ≤ 1 then (j.val:ℝ) + 1 else 0
  let view (t : Σ u : Z, Fin (n u.1)) := (w t.1,b t.1.1 t.2)
  have j := Circuit.refl view
  have one := Circuit.one view
  have residual := ((j.fst.snd.fst.vadd j.fst.fst.fst.fst).vsub j.snd.fst.snd).norm
  have sum : Computes 1 w (fun u : Z => tape (order n) b u.1) (fun u => c u.1 u.2) :=
    total (a := w) (b := fun (u : Z) j => b u.1 j) (order (fun u : Z => n u.1))
      (order_all (fun u : Z => n u.1)) f
      ((residual.le one).cond (j.snd.snd.add one) (Circuit.zero view))
  have tab := tabulate (b := b) (c := c) (source.bind sum)
  -- Replace the input rows by the saved answers and drop the length field.
  let L := tape (order n) c
  have put : Flow 1 n (saved z (tape (order n) b) L) (layout z L) :=
    (recover (order n) z c b).congr (by simp [len,order]) (fun _ _ => rfl) (fun _ _ => rfl)
  have leave := header (Circuit.refl (fun x => (((L x).length : ℝ),z x))).snd L 1
  have realRows (l : List ℝ) : rows l = l := by
    induction l with
    | nil => rfl
    | cons t l ih => exact congrArg (List.cons t) ih
  refine tab.seq ((put.weaken (by decide : 1 ≤ 2)).seq (Flow.weaken ?_ (by decide : 1 ≤ 2)))
  exact leave.congr (by simp [len,L,order])
    (fun x s => by simp [layout,frame])
    (fun x s => by simp [realRows,L,tape,order,c])

end
end Lumii.Driver.Consensus
