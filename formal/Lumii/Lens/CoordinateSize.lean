import Lumii.Lens.Decision

/-! Polynomial bounds for the reduced rational coordinates of the lens sites. -/

namespace Lumii.Lens

namespace CoordinateSize

private def H (q : ℚ) : ℕ := max q.num.natAbs q.den

private theorem H_add (x y : ℚ) : H (x + y) ≤ 2 * H x * H y := by
  have h := Height.mulHeight₁_add_le x y
  rw [NumberField.totalWeight_eq_finrank, Module.finrank_self, pow_one] at h
  simp only [Rat.mulHeight₁_eq_max] at h
  unfold H
  exact_mod_cast h

private theorem H_mul (x y : ℚ) : H (x * y) ≤ H x * H y := by
  have h := Height.mulHeight₁_mul_le x y
  simp only [Rat.mulHeight₁_eq_max] at h
  unfold H
  exact_mod_cast h

private theorem H_neg (x : ℚ) : H (-x) = H x := by
  have h := Height.mulHeight₁_neg x
  simp only [Rat.mulHeight₁_eq_max] at h
  unfold H
  exact_mod_cast h

private theorem H_inv (x : ℚ) : H x⁻¹ = H x := by
  have h := Height.mulHeight₁_inv x
  simp only [Rat.mulHeight₁_eq_max] at h
  unfold H
  exact_mod_cast h

private theorem H_pow (x : ℚ) (n : ℕ) : H (x ^ n) = H x ^ n := by
  have h := Height.mulHeight₁_pow x n
  simp only [Rat.mulHeight₁_eq_max] at h
  unfold H
  exact_mod_cast h

private structure Input (D : ℕ) where
  U : ℕ
  p : Fin D → ℤ
  hU : 2 ≤ U
  hp : ∀ j, |p j| ≤ (U : ℤ)

variable {D : ℕ}

private def Small (f : Input D → ℚ) : Prop :=
  ∃ c : ℕ, ∀ x, H (f x) ≤ x.U ^ c

namespace Small

variable {f g : Input D → ℚ}

private theorem congr (hf : Small f) (h : ∀ x, f x = g x) : Small g :=
  funext h ▸ hf

private theorem const (q : ℚ) : Small (fun _ : Input D => q) :=
  ⟨H q, fun x => Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left x.hU _)⟩

private theorem add (hf : Small f) (hg : Small g) : Small (fun x => f x + g x) := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  refine ⟨1 + a + b, fun x => ?_⟩
  rw [pow_add, pow_add, pow_one]
  exact (H_add _ _).trans (Nat.mul_le_mul (Nat.mul_le_mul x.hU (ha x)) (hb x))

private theorem mul (hf : Small f) (hg : Small g) : Small (fun x => f x * g x) := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  refine ⟨a + b, fun x => ?_⟩
  rw [pow_add]
  exact (H_mul _ _).trans (Nat.mul_le_mul (ha x) (hb x))

private theorem neg (hf : Small f) : Small (fun x => -f x) := by
  obtain ⟨a, ha⟩ := hf
  exact ⟨a, fun x => (H_neg _).le.trans (ha x)⟩

private theorem inv (hf : Small f) : Small (fun x => (f x)⁻¹) := by
  obtain ⟨a, ha⟩ := hf
  exact ⟨a, fun x => (H_inv _).le.trans (ha x)⟩

private theorem sub (hf : Small f) (hg : Small g) : Small (fun x => f x - g x) :=
  (hf.add hg.neg).congr fun _ => (sub_eq_add_neg _ _).symm

private theorem div (hf : Small f) (hg : Small g) : Small (fun x => f x / g x) :=
  (hf.mul hg.inv).congr fun _ => (div_eq_mul_inv _ _).symm

private theorem pow (hf : Small f) (n : ℕ) : Small (fun x => f x ^ n) := by
  obtain ⟨a, ha⟩ := hf
  refine ⟨a * n, fun x => ?_⟩
  rw [H_pow, pow_mul]
  exact Nat.pow_le_pow_left (ha x) n

private theorem sum (v : Input D → Fin D → ℚ) (hv : ∀ j, Small (fun x => v x j)) :
    Small (fun x => ∑ j, v x j) := by
  induction (Finset.univ : Finset (Fin D)) using Finset.induction_on with
  | empty => exact (const 0).congr fun _ => Finset.sum_empty.symm
  | @insert j s hj ih => exact ((hv j).add ih).congr fun _ => (Finset.sum_insert hj).symm

private theorem iterate (hf : Small f) (n : ℕ) : Small (fun x => newton (f x) n) := by
  induction n with
  | zero => exact const 1
  | succ n ih =>
    exact (ih.mul ((const 3).sub (((const 1).add hf).mul (ih.pow 2)))).div (const 2)

private theorem coordinate (hd : 2 ≤ D) (s : Bool) (j : Fin D) :
    Small (fun x => site hd x.U x.p s j) := by
  let n := fun x : Input D => normal (base D x.U) x.p
  have hU : Small (fun x : Input D => (x.U : ℚ)) := by
    refine ⟨1, fun x => ?_⟩
    simp only [H, Rat.num_natCast, Rat.den_natCast, Int.natAbs_natCast, pow_one]
    exact max_le le_rfl (le_trans (by decide : 1 ≤ 2) x.hU)
  have hp (k : Fin D) : Small (fun x : Input D => (x.p k : ℚ)) := by
    refine ⟨1, fun x => ?_⟩
    rw [H, Rat.num_intCast, Rat.den_intCast, pow_one]
    refine max_le (Int.ofNat_le.mp ?_) (le_trans (by decide : 1 ≤ 2) x.hU)
    rw [Int.natCast_natAbs]
    exact x.hp k
  have hBase : Small (fun x : Input D => (base D x.U : ℚ)) :=
    ((const (↑(32 * (D + 1) * D.factorial) : ℚ)).mul (hU.pow D)).congr fun _ => by
      simp [base, minor, mul_assoc]
  have hB : Small (fun x : Input D => (reachScale D x.U : ℚ)) :=
    (hBase.pow ((D + 1) ^ 2)).congr fun _ => by simp [reachScale]
  have hB4 := hB.pow 4
  have hn (k : Fin D) : Small (fun x => (n x k : ℚ)) :=
    ((hBase.pow (k.val + 1)).sub (hp k)).congr fun _ => by simp [n, normal, shift]
  have hLast : Small (fun x => (lastCoord hd (n x) : ℚ)) := hn ⟨D - 1, by omega⟩
  have hSq : Small (fun x => (normSq (n x) : ℚ)) :=
    (sum (fun x k => (n x k : ℚ) ^ 2) fun k => (hn k).pow 2).congr fun _ => by
      simp [normSq]
  have hXi : Small (fun x => xi hd (n x)) := (hSq.div (hLast.pow 2)).sub (const 1)
  have hDisp : Small (fun x => displacement hd x.U (n x)) :=
    (hB4.mul (hXi.iterate (steps D))).div hLast
  have hRad : Small (fun x : Input D => radius D x.U) := hB4.add ((hB.pow 2).div hB4)
  cases s
  · exact ((hSq.inv.add hDisp.neg).div hRad).mul (hn j)
  · exact ((hSq.inv.add hDisp).div hRad).mul (hn j)

end Small

end CoordinateSize

/-- A single exponent, fixed before the input bound and the point, works for
both sides of every lens and every coordinate. -/
theorem site_height {D : ℕ} (hd : 2 ≤ D) :
    ∃ c : ℕ, ∀ (U : ℕ), 2 ≤ U → ∀ p : Fin D → ℤ, (∀ j, |p j| ≤ (U : ℤ)) →
      ∀ (s : Bool) (j : Fin D), let q := site hd U p s j
        q.num.natAbs ≤ U^c ∧ q.den ≤ U^c := by
  have h := fun t : Bool × Fin D => CoordinateSize.Small.coordinate hd t.1 t.2
  unfold CoordinateSize.Small at h
  choose c hc using h
  refine ⟨Finset.univ.sup c, fun U hU p hp s j => ?_⟩
  apply max_le_iff.mp
  exact (hc (s, j) ⟨U, p, hU, hp⟩).trans
    (Nat.pow_le_pow_right (show 0 < U by omega) (Finset.le_sup (Finset.mem_univ (s, j))))

/-- The same exponent works for all finite labelled inputs, including repeated points. -/
theorem labelled_site_height {D : ℕ} (hd : 2 ≤ D) :
    ∃ c : ℕ, ∀ {ι : Type} [Fintype ι] (p : ι → Fin D → ℤ) (i : ι) (s : Bool) (j : Fin D),
      let q := site hd (height p) (p i) s j
      q.num.natAbs ≤ (height p)^c ∧ q.den ≤ (height p)^c := by
  obtain ⟨c, hc⟩ := site_height hd
  refine ⟨c, ?_⟩
  intro ι _ p i
  obtain ⟨hU, hp⟩ := height_spec p
  exact hc _ hU _ (hp i)

/-- List positions serve as labels without any distinctness requirement. -/
theorem list_site_height {D : ℕ} (hd : 2 ≤ D) :
    ∃ c : ℕ, ∀ (p : List (Fin D → ℤ)) (i : Fin p.length) (s : Bool) (j : Fin D),
      let U := height p.get
      let q := site hd U (p.get i) s j
      q.num.natAbs ≤ U^c ∧ q.den ≤ U^c := by
  obtain ⟨c, hc⟩ := labelled_site_height hd
  exact ⟨c, fun p => hc p.get⟩

end Lumii.Lens
