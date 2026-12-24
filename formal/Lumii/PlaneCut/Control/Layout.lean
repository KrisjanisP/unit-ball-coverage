import Lumii.PlaneCut.Control.Boot

/-!
Lossless encoding of the initialization state. Row lists have a length
prefix; the row held in `seek` has fixed width and needs no prefix.
-/

namespace Lumii.PlaneCut.Control.Boot
noncomputable section
open Input Direct Ram

def rowsWords := chunk rowWords

private theorem rowsWords_eq (L M : List Row) (s t : List ℝ) :
    rowsWords L s = rowsWords M t ↔ L = M ∧ s = t :=
  chunk_eq _ rowWords_injective (by decide) L M s t

private def oneRowWords (r : Row) (s : List ℝ) : List ℝ :=
  List.ofFn (rowWords r) ++ s

private theorem oneRowWords_eq (r a : Row) (s t : List ℝ) :
    oneRowWords r s = oneRowWords a t ↔ r = a ∧ s = t := by
  constructor
  · intro h
    obtain ⟨eq,he⟩ := List.append_inj
      (show List.ofFn (rowWords r) ++ s = List.ofFn (rowWords a) ++ t from h)
      (by simp only [List.length_ofFn])
    exact ⟨rowWords_injective (List.ofFn_injective eq),he⟩
  · rintro ⟨rfl,rfl⟩
    rfl

def words : Boot → List ℝ
  | .collect L T n => 0 :: (n : ℝ) :: rowsWords L (rowsWords T [])
  | .ready T D n t => 1 :: (n : ℝ) :: (t : ℝ) :: rowsWords T (rowsWords D.data [])
  | .seek T r A B n t _ => 2 :: (n : ℝ) :: (t : ℝ) ::
      oneRowWords r (rowsWords T (rowsWords A (rowsWords B [])))
  | .rewind T A B n t _ => 3 :: (n : ℝ) :: (t : ℝ) ::
      rowsWords T (rowsWords A (rowsWords B []))
  | .bounds D L n t k x v => 4 :: (n : ℝ) :: (t : ℝ) :: (k : ℝ) :: x :: v ::
      rowsWords D.data (rowsWords L [])
  | .scale D n t k x v i p => 5 :: (n : ℝ) :: (t : ℝ) :: (k : ℝ) ::
      (i : ℝ) :: (p : ℝ) :: x :: v :: rowsWords D.data []
  | .live cpu => 6 :: cpu.words

theorem words_length (s : Boot) : s.words.length = s.width := by
  cases s <;> simp only [words,width,rowsWords,chunk,oneRowWords,List.length_cons,List.length_append,
    List.length_ofFn,List.length_nil,flatten_length,CPU.width] <;> omega

theorem words_injective : Function.Injective words := by
  intro a b h
  cases a <;> cases b <;> norm_num [words,rowsWords_eq,oneRowWords_eq] at h
  case ready.ready T D n t T' D' n' t' =>
    obtain ⟨rfl,rfl,rfl,hd⟩ := h
    have eq : D = D' := by cases D; cases D'; simpa only [Block.mk.injEq] using hd
    rw [eq]
  case bounds.bounds D L n t k x v D' L' n' t' k' x' v' =>
    obtain ⟨rfl,rfl,rfl,rfl,rfl,hd,rfl⟩ := h
    have eq : D = D' := by cases D; cases D'; simpa only [Block.mk.injEq] using hd
    rw [eq]
  case scale.scale D n t k x v i p D' n' t' k' x' v' i' p' =>
    obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,hd⟩ := h
    have eq : D = D' := by cases D; cases D'; simpa only [Block.mk.injEq] using hd
    rw [eq]
  case live.live cpu cpu' => rw [CPU.words_injective h]
  all_goals simp_all

end
end Lumii.PlaneCut.Control.Boot
