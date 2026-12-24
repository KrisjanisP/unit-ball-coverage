import Lumii.PlaneCut.Ram.Events.Order
import Lumii.PlaneCut.Ram.Events.Pay

/-!
Group equal-time contacts. A header holds the group length, its event
time, and a point in the following open gap. A length-zero terminator
holds the high endpoint so even an empty tape has a first time.
-/

namespace Lumii.PlaneCut.Ram.Events
noncomputable section
open Input Direct Sweep

abbrev Groups := List (ℝ × List Row)

def first (hi : ℝ) (G : Groups) := (G.head?.map Prod.fst).getD hi

def buckets (hi : ℝ) : Groups → List ℝ
  | [] => [0,hi,hi]
  | (t,X)::G => (X.length:ℝ)::t::mid t (first hi G)::(flatten rowWords X ++ buckets hi G)

def filled (G : Groups) := ∀ g ∈ G, g.2 ≠ []

theorem pack_filled (X : List (ℝ × Row)) : filled (packStream X) := by
  induction X with
  | nil => simp [filled,packStream]
  | cons p X ih =>
    rcases p with ⟨t,r⟩
    rw [packStream]
    cases h : packStream X with
    | nil => simp [filled]
    | cons q G =>
      rcases q with ⟨u,Y⟩
      rw [h] at ih
      have hY := ih (u,Y) (by simp)
      have hG := fun g (hg : g ∈ G) => ih g (List.mem_cons_of_mem _ hg)
      dsimp only
      split <;> simp [filled,hY] <;> exact fun a b => hG (a,b)

theorem bucket_bound (hi : ℝ) (X : List (ℝ × Row)) :
    (buckets hi (packStream X)).length ≤ 8*X.length+3 := by
  induction X with
  | nil => simp [packStream,buckets]
  | cons p X ih =>
    rcases p with ⟨t,r⟩
    rw [packStream]
    cases h : packStream X with
    | nil => simp [buckets,flatten_length]
    | cons q G =>
      rcases q with ⟨u,Y⟩
      rw [h,buckets] at ih
      dsimp only
      split <;> simp only [buckets,List.length_cons,List.length_nil,List.length_append,flatten_length] at ih ⊢ <;>
        omega

theorem cut_length (z : Segment) : (cut z).length = 6 := List.length_ofFn

def fee (z : Segment) (r : Row) (t : ℝ) := r.pay (Ram.path z t)

def gap (z : Segment) (G : Groups) := mid z.lo (first z.hi G)

theorem lo_eq (z : Segment) : cutWords (.edge z) 4 = z.lo := by cases z <;> rfl

theorem hi_eq (z : Segment) : cutWords (.edge z) 5 = z.hi := by cases z <;> rfl

theorem stream_eq (z : Segment) (X : List Row) (b : ℝ) :
    let G := packStream (sorted z X)
    let x := gap z G
    (stream X (Ram.hits z ∘ Row.key) (fee z) b z.lo z.hi).1 =
      (runStream (fee z) z.hi G x (b+(X.map fun r => fee z r x).sum)).1 := rfl

end
end Lumii.PlaneCut.Ram.Events
