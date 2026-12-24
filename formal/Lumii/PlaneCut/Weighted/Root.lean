import Lumii.PlaneCut.Weighted.Walk

/-!
Group once, then use the active rows to compute the enclosing square,
the exterior score and the depth of the recursion. The order of input
rows can affect the meters, but cannot change the chosen point or score.
-/

open Lumii.SphereChart

namespace Lumii.PlaneCut
noncomputable section
open scoped Classical
open Input Trapezoid

namespace Program
variable (P : Program)

def root (D : Block) : Meter :=
  let k := D.data.length
  if k = 0 then ⟨(0,0),0,0⟩ else
    let b := D.bound
    P.walk (Nat.log P.param.ρ k) D (Direct.Cell.save (Trapezoid.square b)) k 0
      (point b b,(D.data.map Row.outside).sum)

def rootTime := max 0 (workFactor P.base P.timeScale P.machine.power)
def rootSpace := 4 * P.spaceScale

theorem root_spec {D : Block} {w v : Weight} (hp : Positive D.keys) (h : D.Agrees w v) :
    let r := P.root D
    r.answer = Trapezoid.solve P.base D.keys w v ∧
      (r.spent : ℝ) ≤ P.rootTime * (D.data.length : ℝ)^2 ∧
      (r.space : ℝ) ≤ P.rootSpace * D.data.length := by
  have hn : D.data.length = 0 ↔ D.keys = ∅ := by rw [← D.keys_card,Finset.card_eq_zero]
  have ht : 0 ≤ P.rootTime := le_max_left _ _
  have hf : 0 ≤ P.rootSpace := mul_nonneg (by norm_num) P.spaceScale_nonneg
  simp only [root,hn,Trapezoid.solve]
  split
  · exact ⟨rfl,by positivity,by positivity⟩
  · rename_i hne
    have hs := Finset.nonempty_iff_ne_empty.mpr hne
    let a := P.base.start D.keys
    let acc := (point (boxRadius D.keys) (boxRadius D.keys), ∑ k ∈ D.keys, v k)
    have ha : a ∈ P.base.plan.level a 0 := by simp [Plan.level]
    have hh := P.walk_spec hp hs (Nat.zero_add _) ha h rfl 0 acc
    rw [runTally_eq P.builds ⟨fun _ => rfl,fun _ => rfl⟩ hp _ _ _ _
      (Builder.start_record P.builds.toDraws hp)] at hh
    obtain ⟨e,hw,hr⟩ := hh
    obtain ⟨cw,cr⟩ := P.ledger hp hs
    rw [D.bound_eq, D.sum_keys Row.outside v (fun r hr => (h r hr).2), ← D.keys_card]
    exact ⟨e,hw.trans (cw.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))),
      hr.trans cr⟩

/-- Grouping reserves at most `4*n+1` slots. Allow another `n+1` for the
input, and retain this allowance during the root scans and traversal.
Computing the meter does not require rerunning grouping on suffixes. -/
def execute (L : List Row) : Meter :=
  let g := group L
  let D : Block := ⟨g.1, group_keys_nodup L⟩
  let r := P.root D
  ⟨r.answer,1 + 6*L.length + g.2 + r.spent, 5*(L.length+1) + r.space⟩

def time := 8 + P.rootTime
def space := 5 + P.rootSpace

theorem group_allowance (L : List Row) :
    (L.length+1) + groupReserve L ≤ 5*(L.length+1) := by
  have := groupReserve_le L
  omega

private theorem overhead {n k t u s : ℕ} (ht : t ≤ n^2) (hk : k ≤ n)
    (hu : (u : ℝ) ≤ P.rootTime*(k : ℝ)^2) (hs : (s : ℝ) ≤ P.rootSpace*k) :
    ((1+6*n+t+u : ℕ) : ℝ) ≤ P.time*((n : ℝ)+1)^2 ∧
      ((5*(n+1)+s : ℕ) : ℝ) ≤ P.space*((n : ℝ)+1) := by
  have ht' : (t : ℝ) ≤ (n : ℝ)^2 := by exact_mod_cast ht
  have hm : (k : ℝ) ≤ (n : ℝ)+1 :=
    (Nat.cast_le.mpr hk).trans (le_add_of_nonneg_right zero_le_one)
  have hT : 0 ≤ P.rootTime := le_max_left _ _
  have hS : 0 ≤ P.rootSpace := mul_nonneg (by norm_num) P.spaceScale_nonneg
  unfold time space
  push_cast
  constructor
  · have := hu.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hm 2) hT)
    nlinarith
  · have := hs.trans (mul_le_mul_of_nonneg_left hm hS)
    linarith

theorem execute_spec (L : List Row) (hp : ∀ r ∈ L, 0 < r.key.2) :
    let r := P.execute L
    r.answer = Trapezoid.solve P.base (L.map Row.key).toFinset
      (coefficient Row.inside L) (coefficient Row.outside L) ∧
      (r.spent : ℝ) ≤ P.time * ((L.length : ℝ)+1)^2 ∧
      (r.space : ℝ) ≤ P.space * ((L.length : ℝ)+1) := by
  let D := Block.ofList L
  have he : D.keys = (L.map Row.key).toFinset := D.keys_eq.trans (group_keys L)
  have hpos : Positive D.keys := by
    rw [he]
    intro k hk
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hk)
    exact hp r hr
  have h : D.Agrees (coefficient Row.inside L) (coefficient Row.outside L) := by
    intro r hr
    obtain ⟨a,b⟩ := D.agrees_lookup r hr
    rw [lookup_eq_coefficient _ _ _ D.distinct] at a b
    exact ⟨a.trans (group_weights L r.key).1,b.trans (group_weights L r.key).2⟩
  obtain ⟨e,ht,hs⟩ := P.root_spec hpos h
  rw [he] at e
  exact ⟨e,P.overhead (group_tests_le L) (group_length_le L) ht hs⟩

theorem execute_perm {L M : List Row} (h : L.Perm M) (hp : ∀ r ∈ L, 0 < r.key.2) :
    (P.execute L).answer = (P.execute M).answer := by
  have hm : ∀ r ∈ M, 0 < r.key.2 := fun r hr => hp r (h.mem_iff.mpr hr)
  have hc (w : Row → ℝ) : coefficient w L = coefficient w M :=
    funext fun _ => (h.map _).sum_eq
  have he : (L.map Row.key).toFinset = (M.map Row.key).toFinset := by
    ext
    exact List.mem_toFinset.trans ((h.map Row.key).mem_iff.trans List.mem_toFinset.symm)
  rw [(P.execute_spec L hp).1,(P.execute_spec M hm).1,he,hc,hc]

end Program

end
end Lumii.PlaneCut
