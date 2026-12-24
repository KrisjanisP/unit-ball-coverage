import Lumii.Localize.Core
import Lumii.Localize.PeelHead
import Lumii.Localize.PeelRewind
import Lumii.Driver.Build.Flow

/-!
Emit the head, then take the prefixes up to the two closed thresholds.
Both scans push onto the right stack. On the way back copy only the
overlap to the operand stack, leaving the rest of the input in place.
-/

open Lumii.Driver Lumii.Driver.Build Lumii.PlaneCut.Ram Lumii.PlaneCut.Ram.Rewrite

namespace Lumii.Localize
namespace Peel

variable {A B I : Type} [Pack A] [Pack B]

def restore (A B : Type) [Pack A] [Pack B] : Part :=
  ((prepare A).part.seq (back (Saved A) (Net.refl B))).seq (back (Final A) (Net.unit B))

theorem restore_step (P Q T : List B) (d r : ℝ) (a : A) (s : List ℝ) :
    Step (restore A B)
      ⟨(Q.length:ℝ) :: d :: (rows T ++ s),[],rows Q.reverse ++ rows P.reverse,
        (P.length:ℝ) :: r :: words a⟩
      (frame a (P ++ Q) (r :: (rows (Q ++ T) ++ s)))
      (cost (prepare A) + backCost (Saved A) (Net.refl B) * (Q.length+1) +
        backCost (Final A) (Net.unit B) * (P.length+1)) := by
  let k := ((P.length + Q.length : ℕ) : ℝ)
  have f := prepare_step P.length Q.length d r a (rows T ++ s) (rows Q.reverse ++ rows P.reverse)
  have g := back_step (Net.Rep.refl (id : B → B)) Q ((P.length:ℝ),k,a,r)
    (rows T ++ s) [] (rows P.reverse)
  have h := back_step (Net.Rep.unit (id : B → B)) P (k,a,r)
    (rows Q ++ (rows T ++ s)) (rows Q) []
  simp only [words_prod,words_real,List.append_assoc,List.cons_append,List.nil_append,
    List.append_nil,List.map_id,rows_unit_map] at g h
  simp only [frame,List.length_append,rows_append,List.append_assoc]
  exact (f.seq g).seq h

theorem nested (v : I → ℝ) (i : I) (L : List I) :
    L.takeWhile (within v (v i + 4)) =
      L.takeWhile (within v (v i + 2)) ++
        (L.dropWhile (within v (v i + 2))).takeWhile (within v (v i + 4)) := by
  induction L with
  | nil => rfl
  | cons j l ih =>
    by_cases hj : within v (v i + 2) j = true
    · have hk : within v (v i + 4) j = true := by
        simp only [within,decide_eq_true_eq] at hj ⊢
        linarith
      rw [List.takeWhile_cons_of_pos hk,List.takeWhile_cons_of_pos hj,
        List.dropWhile_cons_of_pos hj,List.cons_append,ih]
    · rw [List.takeWhile_cons_of_neg hj,List.dropWhile_cons_of_neg hj,List.nil_append]

def factor (A : Type) [Pack A] (u : Net B ℝ) :=
  cost (start A u) + scanCost u + cost turn + scanCost u + cost (prepare A) +
    backCost (Saved A) (Net.refl B) + backCost (Final A) (Net.unit B)

end Peel

open Peel

def peelCode (A : Type) [Pack A] {B : Type} [Pack B] (u : Net B ℝ) : Part :=
  ((((start A u).part.seq (scan u)).seq turn.part).seq (scan u)).seq (restore A B)

private theorem peel_step {A B I : Type} [Pack A] [Pack B] {u : Net B ℝ}
    {b : I → B} {v : I → ℝ} (hu : u.Rep b v) (i : I) (L : List I) (a : A) (s : List ℝ) :
    Step (peelCode A u)
      ⟨(L.length:ℝ) :: (words a ++ (rows ((i::L).map b) ++ s)),[],[],[]⟩
      (frame a ((front v i L).map b)
        (((rest v i L).length:ℝ) :: (rows ((rest v i L).map b) ++ s)))
      (factor A u * ((front v i L).length+1)) := by
  let U := L.takeWhile (within v (v i + 2))
  let R := L.dropWhile (within v (v i + 2))
  let P := i :: U
  let Q := R.takeWhile (within v (v i + 4))
  let T := R.dropWhile (within v (v i + 4))
  have hL : U ++ R = L := List.takeWhile_append_dropWhile
  have hn : U.length + R.length = L.length := by rw [← List.length_append,hL]
  have hR : Q ++ T = R := List.takeWhile_append_dropWhile
  have hF : front v i L = P ++ Q := congrArg (List.cons i) (nested v i L)
  have hP : rows (U.map b).reverse ++ words (b i) = rows (P.map b).reverse :=
    (rows_rev_cons (b i) (U.map b)).symm
  have h₀ := start_step hu i L.length a (rows (L.map b) ++ s)
  have h₁ := scan_step hu L (v i + 2) s (words (b i)) ((L.length:ℝ) :: words a)
  rw [hP] at h₁
  have h₂ := turn_step U.length R.length (v i) (rows (R.map b) ++ s)
    (rows (P.map b).reverse) (words a)
  rw [hn] at h₂
  have h₃ := scan_step hu R (v i + 4) s (rows (P.map b).reverse)
    ((P.length:ℝ) :: (R.length:ℝ) :: words a)
  have h₄ := restore_step (P.map b) (Q.map b) (T.map b) (v i + 4) R.length a s
  simp only [List.length_map,← List.map_append,hR,← hF] at h₄
  have h := (((h₀.seq h₁).seq h₂).seq h₃).seq h₄
  rw [List.map_cons,rows_cons,List.append_assoc (words (b i))]
  refine h.mono ?_
  rw [hF,List.length_append]
  simp only [factor,P,U,Q,List.length_cons,Nat.add_mul,Nat.mul_add,Nat.mul_one]
  omega

theorem peel_run (A : Type) [Pack A] {B : Type} [Pack B] (u : Net B ℝ) :
    ∃ C : ℕ, ∀ {I : Type} (b : I → B) (v : I → ℝ), u.Rep b v →
      ∀ (i : I) (L : List I) (a : A) (s : List ℝ),
        (peelCode A u).Runs
          ⟨(L.length:ℝ) :: (words a ++ (rows ((i::L).map b) ++ s)),[],[],[]⟩
          (frame a ((front v i L).map b)
            (((rest v i L).length:ℝ) :: (rows ((rest v i L).map b) ++ s)))
          (C * ((front v i L).length+1)) (C * (L.length+2) + s.length) := by
  refine ⟨21 + width A + width B + factor A u, ?_⟩
  intro I b v hu i L a s
  refine (peel_step hu i L a s).run.mono (Nat.mul_le_mul_right _ (by omega)) ?_
  have hf : (front v i L).length+1 ≤ L.length+2 := by
    have h : L.takeWhile (within v (v i + 4)) ++ L.dropWhile (within v (v i + 4)) = L :=
      List.takeWhile_append_dropWhile
    have hl := congrArg List.length h
    rw [List.length_append] at hl
    change (i :: L.takeWhile (within v (v i + 4))).length+1 ≤ _
    rw [List.length_cons]
    omega
  have hm := Nat.mul_le_mul_left (factor A u) hf
  simp only [Quad.size,List.length_cons,List.length_append,words_length,rows_length,
    List.length_map,List.length_nil,Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.mul_two] at hm ⊢
  omega

end Lumii.Localize
