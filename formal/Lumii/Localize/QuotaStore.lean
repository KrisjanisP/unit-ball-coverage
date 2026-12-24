import Lumii.Localize.QuotaFeed

/-! A finite quota table suffices for the streamed updates and the final scan. -/

namespace Lumii.Localize.Profile

open Lumii.WeightScript Lumii.ScoreBound
open private callback from Lumii.Localize.QuotaFeed

noncomputable section

variable {X I : Type} {cap : ℕ}

abbrev Slots (X : Type) (cap : ℕ) := Fin (cap + 1) → Option (X × ℕ)

def writeSlot (cost : X → ℝ) (t : Slots X cap) (u : X × ℤ) : Slots X cap :=
  if h : u.2.toNat ≤ cap then
    let i : Fin (cap + 1) := ⟨u.2.toNat, Nat.lt_succ_of_le h⟩
    Function.update t i (choose cost (t i) (some (u.1, u.2.toNat)))
  else t

def trim (cap : ℕ) (t : ℕ → Option (X × ℕ)) : Slots X cap :=
  fun i => t i.val

def extend (t : Slots X cap) (i : ℕ) : Option (X × ℕ) :=
  if h : i ≤ cap then t ⟨i, Nat.lt_succ_of_le h⟩ else none

private theorem writeSlot_trim (cost : X → ℝ) (t : ℕ → Option (X × ℕ)) (u : X × ℤ) :
    writeSlot cost (trim cap t) u = trim cap (callback cost t u) := by
  funext i
  by_cases h : u.2.toNat ≤ cap
  · by_cases hi : i.val = u.2.toNat
    · have he : i = ⟨u.2.toNat, Nat.lt_succ_of_le h⟩ := Fin.ext hi
      rw [he]
      simp only [writeSlot, dite_eq_left h, trim, callback, Function.update_self]
    · have he : i ≠ (⟨u.2.toNat, Nat.lt_succ_of_le h⟩ : Fin (cap + 1)) :=
        fun e => hi (congrArg Fin.val e)
      simp only [writeSlot, dite_eq_left h, trim, callback,
        Function.update_of_ne he, Function.update_of_ne hi]
  · have hi : i.val ≠ u.2.toNat := by
      have hb := i.isLt
      omega
    simp only [writeSlot, dite_eq_right h, trim, callback, Function.update_of_ne hi]

theorem feed_trim (cost : X → ℝ) (Q : Code X I) (w : I → ℤ)
    (t : ℕ → Option (X × ℕ)) :
    feed (writeSlot cost) Q w 0 (trim cap t) =
      trim cap (feed (callback cost) Q w 0 t) := by
  have fold_trim (L : List (X × ℤ)) (s : ℕ → Option (X × ℕ)) :
      L.foldl (writeSlot cost) (trim cap s) = trim cap (L.foldl (callback cost) s) := by
    induction L generalizing s with
    | nil => rfl
    | cons u L ih => simp only [List.foldl_cons, writeSlot_trim, ih]
  simpa only [feed_eq] using fold_trim (intOffers Q w 0) t

private theorem scan_extend_trim (cost : X → ℝ) (t : ℕ → Option (X × ℕ))
    (q n : ℕ) (h : q + n ≤ cap + 1) :
    scan cost (extend (trim cap t)) q n = scan cost t q n := by
  induction n generalizing q with
  | zero => rfl
  | succ n ih =>
    have hq : q ≤ cap := by omega
    have hnext : q + 1 + n ≤ cap + 1 := by omega
    simp only [scan, ih (q + 1) hnext, extend, dite_eq_left hq, trim]

def runSlots (cost : X → ℝ) (Q : Code X I) (w : I → ℕ) (N : ℕ) :
    List (Option (X × ℕ)) :=
  scan cost
    (extend (feed (writeSlot (cap := N) cost) Q (fun i => (w i : ℤ)) 0 (fun _ => none)))
    0 (N + 1)

theorem runSlots_eq (cost : X → ℝ) (Q : Code X I) (w : I → ℕ) (N : ℕ) :
    runSlots cost Q w N = runTable cost Q w N := by
  rw [runSlots, runTable, show (fun _ : Fin (N + 1) => (none : Option (X × ℕ))) =
    trim N (fun _ => none) from rfl, feed_trim]
  exact scan_extend_trim cost _ _ _ (by omega)

theorem feed_in_range {level : X → ℕ} {cost : X → ℝ} {Q : Code X I} {w : I → ℕ} {N : ℕ}
    (hd : Dominates level cost (natOffers Q w)) (hb : ∀ x, level x ≤ N) :
    ∀ u ∈ intOffers Q (fun i => (w i : ℤ)) 0, u.2.toNat ≤ N := by
  intro u hu
  have hm : (u.1, u.2.toNat) ∈ natOffers Q w := List.mem_map_of_mem hu
  exact (hd.1 _ hm).trans (hb u.1)

end

end Lumii.Localize.Profile
