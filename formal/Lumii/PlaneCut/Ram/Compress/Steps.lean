import Lumii.PlaneCut.Ram.Compress.Control
import Lumii.PlaneCut.Ram.Compress.Move

/-!
The three transitions of the depth-first merge. At a proper descent
both child summaries have the same known length, even when the input
contains repeated triples. Only the left summary waits on tape 1.
-/

namespace Lumii.PlaneCut.Ram.Compress
noncomputable section
open Input Rewrite Pad

def merge (p : Part) := control park (recover.seq p)
def budget (c : ℕ) := 60+header+(Part.line enter).size+park.size+recover.size+c

def call (n m : ℕ) (s : List ℝ) := (1:ℝ)::(n:ℝ)::(m:ℝ)::s
def wait (n m : ℕ) (s : List ℝ) := (1+1:ℝ)::(n:ℝ)::(m:ℝ)::s
def pair (m : ℕ) (s : List ℝ) := (1+1+1:ℝ)::(m:ℝ)::s

theorem keys_append (X Y : List Key) :
    flatten key3 (X++Y) = flatten key3 X ++ flatten key3 Y := by
  rw [flatten,List.flatMap_append]; rfl

theorem small (p : Part) (c n m : ℕ) (hn : n ≤ m) (s L A S : List ℝ) :
    (merge p).Laps ⟨call n m s,L,A,S⟩ ⟨s,L,A,S⟩
      (budget c) (budget c+s.length+L.length+A.length+S.length) := by
  have h := Part.line_run enter ⟨[n,m],[],[],[]⟩ empty ⟨s,L,A,S⟩
    ⟨rfl,rfl,rfl,rfl⟩ (by
      rw [Rule.eval,enter,Tree.eval]
      split
      · rfl
      · rename_i he
        exact (he ((Expr.yes_weak ..).mpr (show (n:ℝ) ≤ m by exact_mod_cast hn))).elim)
  refine (control_entry park (recover.seq p) h).mono (by unfold budget; omega) ?_
  simp only [Quad.size,Quad.join,List.length_append,List.length_cons,List.length_nil,budget]
  omega

theorem descend (p : Part) (c n m : ℕ) (hn : m < n+n) (s L A S : List ℝ) :
    (merge p).Laps ⟨call (n+n) m s,L,A,S⟩ ⟨call n m (wait n m s),L,A,S⟩
      (budget c) (budget c+s.length+L.length+A.length+S.length) := by
  have h := Part.line_run enter ⟨[(n+n:ℕ),m],[],[],[]⟩
    ⟨call n m (wait n m []),[],[],[]⟩ ⟨s,L,A,S⟩ ⟨rfl,rfl,rfl,rfl⟩ (by
      rw [Rule.eval,enter,Tree.eval]
      split
      · rename_i he
        have hle : ((n+n:ℕ):ℝ) ≤ m := (Expr.yes_weak ..).mp he
        exact (not_le.mpr hn (by exact_mod_cast hle)).elim
      · let v := ((n+n:ℕ):ℝ)/(1+1)
        change ((),(⟨[1,v,m,1+1,v,m],[],[],[]⟩ : Stacks)) = _
        have hv : v = n := by unfold v; push_cast; ring
        rw [hv]; rfl)
  refine (control_entry park (recover.seq p) h).mono (by unfold budget; omega) ?_
  simp only [Quad.size,Quad.join,List.length_append,List.length_cons,List.length_nil,budget]
  omega

theorem suspend (p : Part) (c n : ℕ) (X : List Key) (s L A S : List ℝ) :
    let m := X.length
    (merge p).Laps ⟨wait n m s,flatten key3 X ++ L,A,S⟩
      ⟨call n m (pair m s),L,flatten key3 X.reverse ++ A,S⟩
      (budget c*(m+1)) (budget c+6*m+s.length+L.length+A.length+S.length) := by
  have h := control_park (recover.seq p) (park_run X n s L A S)
  refine h.mono ?_ ?_
  · have ht := Nat.mul_le_mul_right (X.length+1) (show header+park.size ≤ budget c by
      unfold budget; omega)
    rw [Nat.add_mul,Nat.mul_succ header] at ht
    omega
  · simp only [Quad.size,List.length_append,List.length_cons,flatten_length,budget]; omega

variable {C : Reduce.Catalogue Key} {M : Reduce.Machine C} {p : Part} {c : ℕ}

theorem combine (hp : Halves M p c) (X Y : List Key) (he : Y.length = X.length)
    (hm : 0 < X.length) (hl : C.limit ≤ X.length) (s L A S : List ℝ) :
    let m := X.length
    let r := M.half (X++Y)
    (merge p).Laps ⟨pair m s,flatten key3 Y ++ L,flatten key3 X.reverse ++ A,S⟩
      ⟨s,flatten key3 r.1 ++ L,A,S⟩ (budget c*(m+1)+budget c*r.2)
      (budget c+9*m+budget c*r.2+s.length+L.length+A.length+S.length) := by
  have h₀ := recover_run X s (flatten key3 Y ++ L) A S
  have h₁ := hp (X++Y) X.length (by rw [List.length_append,he,two_mul]) hm hl s L A S
  rw [List.length_append,he,keys_append,List.append_assoc] at h₁
  have h := control_halve park (h₀.join h₁)
  have ht := Nat.mul_le_mul_right (M.half (X++Y)).2 (show c ≤ budget c by unfold budget; omega)
  refine h.mono ?_ ?_
  · have hu := Nat.mul_le_mul_right (X.length+1) (show header+recover.size ≤ budget c by
      unfold budget; omega)
    rw [Nat.add_mul,Nat.mul_succ header] at hu
    omega
  · have hu : 30+header+recover.size ≤ budget c := by unfold budget; omega
    simp only [Quad.size,List.length_append,List.length_cons,List.length_reverse,flatten_length,
      he,max_le_iff]
    omega

end
end Lumii.PlaneCut.Ram.Compress
