import Lumii.PlaneCut.Ram.Dfs.Quadratic
import Lumii.PlaneCut.Ram.Device.Relocate
import Lumii.PlaneCut.Ram.Radius.Pass

/-!
Closed planar depth with ordinary radii. The input tape contains
`[x,y,r,inside,outside]` for each occurrence. The machine itself
squares the radii, then runs the linked cutting search. No input
length, sorted order or grouping information is supplied.
-/

open Lumii.SphereChart
namespace Lumii.PlaneCut.Ram.Radius
open Input Device

set_option compiler.extract_closed false in
@[noinline] def generate (u : Unit) : Device 15 2 := (Dfs.generate u).prepend code

noncomputable def solver : Device 15 2 := Dfs.solver.prepend code

theorem generate_eq : generate () = solver := congrArg (·.prepend code) Dfs.generate_eq

noncomputable section

def clock := Dfs.clock + 30
def words := max Dfs.words 40

private theorem run {L : List Row} {n : ℕ} (hlen : L.length = n)
    {a : Answer} {t : ℕ} (ht : t ≤ Dfs.clock * (n+1)^2)
    (he : ∀ i ≥ t, Dfs.solver.output
      (Dfs.solver.step^[i] (Store.start (L.map square))) = some a)
    (hw : ∀ i, (Dfs.solver.step^[i] (Store.start (L.map square))).width ≤ Dfs.words * (n+1)) :
    ∃ j ≤ clock * (n+1)^2,
      (∀ i ≥ j, solver.output (solver.step^[i] (Store.start L)) = some a) ∧
      ∀ i, (solver.step^[i] (Store.start L)).width ≤ words * (n+1) := by
  obtain ⟨k,hk,hstart,hsize⟩ := pass (Dfs.solver.prepend_fits code) L
  have resume (i : ℕ) (hi : k ≤ i) :
      solver.step^[i] (Store.start L) =
        moved code (Dfs.solver.step^[i-k] (Store.start (L.map square))) := by
    rw [← Nat.sub_add_cancel hi, Function.iterate_add_apply, Nat.add_sub_cancel]
    rw [solver,hstart]
    exact Dfs.solver.prepend_iterate code (Store.start (L.map square)) _
  refine ⟨t+k,?_,?_,?_⟩
  · rw [clock,Nat.add_mul]
    apply Nat.add_le_add ht
    exact le_trans (by omega : k ≤ 30*(n+1))
      (Nat.mul_le_mul_left 30 (Nat.le_self_pow (by decide : 2 ≠ 0) _))
  · intro i hi
    rw [resume i (by omega),solver,prepend_output]
    exact he _ (by omega)
  · intro i
    rcases le_or_gt k i with h|h
    · rw [resume i h,moved_width]
      exact (hw _).trans (Nat.mul_le_mul_right _ (le_max_left _ _))
    · exact (hsize i h.le).trans (le_trans (by omega : 40+5*L.length ≤ 40*(n+1))
        (Nat.mul_le_mul_right _ (le_max_right _ _)))

theorem empty :
    ∃ t ≤ clock, (∀ j ≥ t, solver.output (solver.step^[j] (Store.start [])) = some (0,0)) ∧
      ∀ i, (solver.step^[i] (Store.start [])).width ≤ words := by
  obtain ⟨t,ht,he,hw,_⟩ := Dfs.solver_spec [] (by simp) (by simp)
  have h := run (L := []) (n := 0) rfl (a := (0,0)) ht he hw
  simpa only [zero_add,one_pow,mul_one] using h

variable {α : Type*}

def depth (A : Finset α) (z : α → Plane) (r w v : α → ℝ) (x : Plane) :=
  ∑ i ∈ A, if dist x (z i) < r i then w i
    else if dist x (z i) = r i then w i + v i else v i

theorem depth_eq (A : Finset α) (z : α → Plane) (r w v : α → ℝ)
    (hp : ∀ i ∈ A, 0 < r i) (x : Plane) :
    depth A z r w v x = inputScore A (fun i => (z i,r i ^ 2)) w v x := by
  refine Finset.sum_congr rfl ?_
  intro i hi
  have h := (hp i hi).le
  have d := norm_nonneg (x - z i)
  simp only [dist_eq_norm,sq_le_sq₀ d h,sq_le_sq₀ h d]
  rcases lt_trichotomy ‖x - z i‖ (r i) with hl | he | hg
  · simp [hl,hl.le,not_le_of_gt hl]
  · simp [he]
  · simp [not_lt_of_ge hg.le,hg.ne',hg.le,hg.not_ge]

/-- Choose the same attaining point for every ordering of the input
rows. The input itself, including duplicates, counts against the bound. -/
theorem indexed (A : Finset α) (z : α → Plane) (r w v : α → ℝ)
    (hp : ∀ i ∈ A, 0 < r i) (hn : ∀ i ∈ A, 0 ≤ w i ∧ 0 ≤ v i) :
    ∃ x, (∀ y, depth A z r w v y ≤ depth A z r w v x) ∧
      ∀ {L : List Row}, L.Perm (rows A (fun i => (z i,r i)) w v) →
        ∃ t ≤ clock * (A.card+1)^2,
          (∀ j ≥ t, solver.output (solver.step^[j] (Store.start L)) =
            some (x,depth A z r w v x)) ∧
          ∀ i, (solver.step^[i] (Store.start L)).width ≤ words * (A.card+1) := by
  let k := fun i => (z i,r i ^ 2)
  let a := Stopped.indexed A k w v
  have hk : ∀ i ∈ A, 0 < (k i).2 := fun i hi => pow_pos (hp i hi) _
  obtain ⟨ha,hm⟩ := Stopped.indexed_spec A k w v hk hn
  have eq : depth A z r w v a.1 = a.2 := (depth_eq A z r w v hp _).trans ha.symm
  refine ⟨a.1,fun y => ?_,?_⟩
  · rw [eq,depth_eq A z r w v hp]; exact hm y
  intro L hl
  have hlen : L.length = A.card := hl.length_eq.trans (by simp [rows])
  have hs : (L.map square).Perm (rows A k w v) := by
    simpa only [rows,List.map_map,Function.comp_def,square,k] using hl.map square
  obtain ⟨t,ht,he,hw,_⟩ := Dfs.solver_indexed A k w v hs hk hn
  rw [eq]
  exact run hlen ht he hw

end
end Lumii.PlaneCut.Ram.Radius

namespace Lumii.PlaneCut.Ram
noncomputable section
open Input

/-- Closed planar depth. The machine reads the ordinary radius, and
returns the point and its exact depth. No general-position, distinctness
or size hypothesis beyond nonemptiness is needed for the unshifted bounds. -/
theorem closed_planar_depth :
    ∃ (M : Device 15 2) (T W : ℕ), 0 < T ∧ 0 < W ∧
      ∀ (m : ℕ), 0 < m → ∀ (z : Fin m → Plane) (r w v : Fin m → ℝ),
        (∀ i, 0 < r i) → (∀ i, 0 ≤ w i ∧ 0 ≤ v i) →
        let L : List Row := List.ofFn fun i => ⟨(z i,r i),w i,v i⟩
        let f := fun x => ∑ i, if dist x (z i) < r i then w i
          else if dist x (z i) = r i then w i + v i else v i
        ∃ (x : Plane) (t : ℕ), t ≤ T * m^2 ∧
          (∀ j ≥ t, M.output (M.step^[j] (Store.start L)) = some (x,f x)) ∧
          (∀ i, (M.step^[i] (Store.start L)).width ≤ W * m) ∧ ∀ y, f y ≤ f x := by
  refine ⟨Radius.solver,Radius.clock*4,Radius.words*2,?_,?_,?_⟩
  · unfold Radius.clock; positivity
  · unfold Radius.words; positivity
  intro m hm z r w v hp hn
  obtain ⟨x,hx,hs⟩ := Radius.indexed Finset.univ z r w v (fun i _ => hp i) (fun i _ => hn i)
  have hperm : (List.finRange m).Perm (Finset.univ : Finset (Fin m)).toList := by
    apply (List.perm_ext_iff_of_nodup (List.nodup_finRange _) (Finset.nodup_toList _)).mpr
    simp
  have h := hs (hperm.map (fun i => (⟨(z i,r i),w i,v i⟩ : Row)))
  rw [Finset.card_univ,Fintype.card_fin,← List.ofFn_eq_map] at h
  obtain ⟨t,ht,he,hw⟩ := h
  have h2 : m+1 ≤ 2*m := by omega
  refine ⟨x,t,ht.trans ?_,he,fun i => (hw i).trans ?_,hx⟩
  · rw [Nat.mul_assoc]
    apply Nat.mul_le_mul_left
    simpa only [Nat.mul_pow,show (2:ℕ)^2 = 4 from rfl] using Nat.pow_le_pow_left h2 2
  · rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ h2

end
end Lumii.PlaneCut.Ram
