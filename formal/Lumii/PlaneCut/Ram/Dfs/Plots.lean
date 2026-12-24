import Lumii.PlaneCut.Ram.Compress
import Lumii.PlaneCut.Ram.Dfs.Drawn

/-!
Separate the two remaining local programs. The halver need only handle
equal-size inputs above the catalogue cutoff. The plotter sees at most
the fixed root capacity of keys, and no active rows. The caller supplies
the parent count as a scalar and the rows are an opaque suffix.
-/

namespace Lumii.PlaneCut.Ram.Dfs
noncomputable section
open Input Direct Rewrite Device Stopped

def rootExponent (P : Program) := P.family.rootExp P.param.ρ

def summary (P : Program) (D : Block) :=
  P.machine.runPadded P.param.ρ (Nat.clog 2 D.data.length) D.padSorted.1

theorem summary_spec (P : Program) (D : Block) (hk : 0 < D.data.length) :
    let X := (summary P D).kept
    D.padSorted.1.length = 2^Nat.clog 2 D.data.length ∧
      0 < X.length ∧ X.length ≤ 2^rootExponent P ∧ ∀ k ∈ X, k ∈ D.keys := by
  have hr : 0 < P.param.ρ := lt_of_lt_of_le (by decide : 0 < 2) P.param.ratio
  have hn : D.keys.Nonempty := Finset.card_pos.mp (by rw [D.keys_card]; exact hk)
  have he : summary P D = P.machine.run P.param.ρ D.keys := by
    rw [summary,D.padSorted_spec.1,Reduce.Machine.run,D.keys_card]
  obtain ⟨hl,_,hmem,_⟩ := Reduce.pad_spec D.keys hn
  obtain ⟨hs,hp,hu,_⟩ := P.family.compress_spec P.param.ρ hr D.keys hn
  rw [D.keys_card] at hl
  dsimp only
  rw [D.padSorted_spec.1,he,(P.machine.run_spec _ D.keys hn).1]
  exact ⟨hl,hp,hu,fun k h => (hmem k).mp (hs.subset h)⟩

theorem summary_floors (P : Program) (D : Block) (c : Cell) (b : ℝ) (r : Answer) :
    let z := P.stage D c.expand b r
    (summary P D).spent ≤ z.spent ∧ (summary P D).space ≤ z.space :=
  ⟨Nat.le_add_right _ _,Nat.le_add_right _ _⟩

def plot (P : Program) (X : List Key) (c : Cell) :=
  (Reduce.Table.select c.expand P.param.ρ P.param.j X (P.machine.finish X).1).1

def Plots (P : Program) (q : Part) (B : ℕ) :=
  ∀ (X : List Key), 0 < X.length → X.length ≤ 2^rootExponent P → (∀ k ∈ X, 0 < k.2) →
    ∀ (k n : ℕ) (c : Cell) (d b : ℝ) (r : Answer) (S : List ℝ),
    let H := plot P X c
    let F := Direct.cuts H c.expand
    let U := (Wall.drawing.pieces H c.expand).map Cell.save
    q.Runs ⟨(X.length:ℝ)::(k:ℝ)::saved P.param.ρ n c d b r,flatten Pad.key3 X,[],S⟩
      ⟨Boundary.frame F.length k b r (Boundary.ticket U.length k P.param.ρ n d b []),
        flatten cutWords F,flatten cellWords U.reverse,S⟩ B (B+S.length)

theorem Eligible.positive {P : Program} {n : ℕ} {D : Block} {c : Cell} {d : ℝ}
    (h : Eligible P n D c d) : Positive D.keys := by
  obtain ⟨S,j,a,hp,_,_,ha,hd,_,_⟩ := h
  rw [hd,(Builder.level_record P.builds hp ha).active]
  exact fun k hk => hp k (conflicts_subset hk)

variable {P : Program} {p q : Part} {C B : ℕ}

theorem Plots.produce (hq : Plots P q B) (hp : Compress.Halves P.machine p C) :
    MakesDrawing P ((Compress.part (rootExponent P) p).seq q)
      (Compress.factor (rootExponent P) C+B+24) := by
  intro n D c d b r S ha hk
  let k := D.data.length
  let X := (summary P D).kept
  let e := d/P.param.ρ
  let s := (k:ℝ)::saved P.param.ρ n c e b r
  let T := flatten rowWords D.data ++ S
  let a := Compress.factor (rootExponent P) C
  let z := P.stage D c.expand b r
  obtain ⟨hl,hx,hu,hm⟩ := summary_spec P D (eligible_pos ha hk)
  have hr : 0 < P.param.ρ := lt_of_lt_of_le (by decide : 0 < 2) P.param.ratio
  have h₀ := Compress.run hp _ _ hr _ hl s [] [] T
  simp only [List.append_nil,List.length_nil,Nat.add_zero] at h₀
  have h₁ := hq X hx hu (fun u h => ha.positive u (hm u h)) k n c e b r T
  obtain ⟨ht,hw⟩ := summary_floors P D c b r
  obtain ⟨hs,hv⟩ := front_floors P D c b r
  have hn : 0 < z.spent := lt_of_lt_of_le (by positivity) hs
  have hv' : 0 < z.space := lt_of_lt_of_le (by omega) hv
  refine (h₀.join h₁).mono ?_ ?_
  · change a*(summary P D).spent+B ≤ (a+B+24)*z.spent
    rw [Nat.add_mul (a+B),Nat.add_mul a]
    exact le_trans (Nat.add_le_add (Nat.mul_le_mul_left _ ht)
      (Nat.le_mul_of_pos_right _ hn)) (Nat.le_add_right _ _)
  · change max (a*(summary P D).space+s.length+T.length) (B+T.length) ≤
      (a+B+24)*z.space+S.length
    have hₐ : a*(summary P D).space ≤ a*z.space := Nat.mul_le_mul_left _ hw
    have hᵦ := Nat.le_mul_of_pos_right B hv'
    have hₖ : D.data.length+1 ≤ z.space := hv
    rw [Nat.add_mul (a+B),Nat.add_mul a,show s.length = 19 from rfl,
      show T.length = 5*D.data.length+S.length by rw [List.length_append,flatten_length]]
    omega

def residual (P : Program) (p q : Part) :=
  ((Compress.part (rootExponent P) p).seq q).seq Boundary.part

def residualCost (P : Program) (C B : ℕ) :=
  Compress.factor (rootExponent P) C+B+24+Boundary.factor

theorem Plots.afterPad (hq : Plots P q B) (hp : Compress.Halves P.machine p C) :
    AfterPad P (residual P p q) (residualCost P C B) := (hq.produce hp).afterPad

/-- Both local segments and both constants precede the choice of input. -/
theorem refined_indexed {α : Type*} (p q : Part) (C B : ℕ)
    (hp : Compress.Halves program.machine p C) (hq : Plots program q B)
    (A : Finset α) (k : α → Key) (w v : α → ℝ)
    {L : List Row} (hl : L.Perm (rows A k w v))
    (hr : ∀ i ∈ A, 0 < (k i).2) (hn : ∀ i ∈ A, 0 ≤ w i ∧ 0 ≤ v i) :
    let M := machine program.param.ρ (splitCode (layout program.param.ρ) (residual program p q))
    let r := Stopped.indexed A k w v
    let K := multiplier (frontFactor+residualCost program C B)
    ∃ t : ℕ, (t : ℝ) ≤ K * timeConstant * ((A.card : ℝ)+1)^2 ∧
      (∀ j ≥ t, M.output (M.step^[j] (Store.start L)) = some r) ∧
      (∀ i, ((M.step^[i] (Store.start L)).width : ℝ) ≤
        K * spaceConstant * ((A.card : ℝ)+1)) ∧
      r.2 = inputScore A k w v r.1 ∧ ∀ x, inputScore A k w v x ≤ r.2 :=
  padded_indexed _ _ (hq.afterPad hp) A k w v hl hr hn

end
end Lumii.PlaneCut.Ram.Dfs
