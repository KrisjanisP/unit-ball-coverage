import Lumii.PlaneCut.Ram.Fast.Run

/-!
The closed planar depth theorem with a distinct-support bound. The
machine sorts the m labelled rows and only the k distinct rims enter
the cutting search. Both bounds concern the very same execution.
-/

open Lumii.SphereChart
namespace Lumii.PlaneCut.Ram
noncomputable section
open Input

namespace Fast

theorem support_count {α : Type*} (A : Finset α) (z : α → Plane) (r : α → ℝ)
    (hp : ∀ i ∈ A, 0 < r i) :
    (A.image (fun i => (z i,r i^2))).card = (A.image (fun i => (z i,r i))).card := by
  let g : Key → Key := fun t => (t.1,t.2^2)
  let f := fun i => (z i,r i)
  have hi : Set.InjOn g ↑(A.image f) := by
    intro a ha b hb
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hb
    simp only [g,f,Prod.mk.injEq,sq_eq_sq₀ (hp i hi).le (hp j hj).le]
    exact id
  have he := Finset.card_image_of_injOn hi
  rw [Finset.image_image] at he
  exact he

def clock := factor*2 + Dfs.clock*4

private theorem charge {m k : ℕ} (hm : 0 < m) (hk : 0 < k) (hle : k ≤ m) :
    let c := factor * bill m + Dfs.clock * (k+1)^2
    c ≤ clock * (m*(Nat.clog 2 m+1)+k^2) ∧ c ≤ clock * m^2 := by
  have bound (d : ℕ) (h : m*(Nat.clog 2 m+1) ≤ d) (h' : k^2 ≤ d) :
      factor * bill m + Dfs.clock * (k+1)^2 ≤ clock * d := by
    rw [clock,Nat.add_mul,Nat.mul_assoc factor,Nat.mul_assoc Dfs.clock]
    apply Nat.add_le_add (Nat.mul_le_mul_left _ _) (Nat.mul_le_mul_left _ _)
    · apply le_trans _ (Nat.mul_le_mul_left 2 h)
      rw [bill,← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (by omega)
    · apply le_trans _ (Nat.mul_le_mul_left 4 h')
      simpa only [Nat.mul_pow,show (2:ℕ)^2 = 4 from rfl] using
        Nat.pow_le_pow_left (show k+1 ≤ 2*k by omega) 2
  have hc : Nat.clog 2 m ≤ m-1 := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
    (by have := Nat.lt_two_pow_self (n := m-1); omega)
  refine ⟨bound _ (Nat.le_add_right _ _) (Nat.le_add_left _ _),
    bound _ ?_ (Nat.pow_le_pow_left hle 2)⟩
  rw [sq]
  exact Nat.mul_le_mul_left m (by omega)

end Fast

/-- Ordinary radii, independent closed-side weights, and no restriction
on coincidences, tangencies or simultaneous contacts. Count distinct
supports by the centre and the ordinary radius, ignoring both weights. -/
theorem grouped_planar_depth :
    ∃ (M : Device 15 2) (T W : ℕ), 0 < T ∧ 0 < W ∧
      ∀ (m : ℕ), 0 < m → ∀ (z : Fin m → Plane) (r w v : Fin m → ℝ),
        (∀ i, 0 < r i) → (∀ i, 0 ≤ w i ∧ 0 ≤ v i) →
        let L : List Row := List.ofFn fun i => ⟨(z i,r i),w i,v i⟩
        let k := (Finset.univ.image (fun i => (z i,r i))).card
        let f := fun x => ∑ i, if dist x (z i) < r i then w i
          else if dist x (z i) = r i then w i + v i else v i
        ∃ (x : Plane) (t : ℕ), t ≤ T * (m*(Nat.clog 2 m+1)+k^2) ∧ t ≤ T * m^2 ∧
          (∀ j ≥ t, M.output (M.step^[j] (Store.start L)) = some (x,f x)) ∧
          (∀ i, (M.step^[i] (Store.start L)).width ≤ W * m) ∧ ∀ y, f y ≤ f x := by
  refine ⟨Fast.solver,Fast.clock,Fast.words*2,?_,?_,?_⟩
  · unfold Fast.clock Dfs.clock; positivity
  · unfold Fast.words Dfs.words; positivity
  intro m hm z r w v hp hn
  let k := (Finset.univ.image (fun i => (z i,r i))).card
  have hk : 0 < k := Finset.card_pos.mpr <| Finset.Nonempty.image
    ⟨⟨0,hm⟩,Finset.mem_univ _⟩ _
  have hle : k ≤ m := Finset.card_image_le.trans (by rw [Finset.card_univ,Fintype.card_fin])
  obtain ⟨x,hx,hs⟩ := Fast.indexed Finset.univ z r w v (fun i _ => hp i) (fun i _ => hn i)
  have hperm : (List.finRange m).Perm (Finset.univ : Finset (Fin m)).toList := by
    apply (List.perm_ext_iff_of_nodup (List.nodup_finRange _) (Finset.nodup_toList _)).mpr
    simp
  have h := hs (hperm.map (fun i => (⟨(z i,r i),w i,v i⟩ : Row)))
  rw [Fast.support_count Finset.univ z r (fun i _ => hp i),
    Finset.card_univ,Fintype.card_fin,← List.ofFn_eq_map] at h
  obtain ⟨t,ht,ho,hw⟩ := h
  obtain ⟨h₁,h₂⟩ := Fast.charge hm hk hle
  refine ⟨x,t,ht.trans h₁,ht.trans h₂,ho,fun i => (hw i).trans ?_,hx⟩
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (by omega)

end
end Lumii.PlaneCut.Ram
