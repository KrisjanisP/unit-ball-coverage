import Lumii.PlaneCut.Ram.Fast

/-!
One duplicated rim, a second rim tangent to it, and arbitrarily many
additional rims through the same contact. All sides weigh one. At the
first split size, check both the control path and the numerical answer
for every input ordering, with insertion and with sorted grouping.
-/

open Lumii.SphereChart Lumii.PlaneCut Lumii.PlaneCut.Ram

namespace MaxCover.CuttingSpec
noncomputable section

abbrev Label (n : ℕ) := Fin 3 ⊕ Fin n

def z (n : ℕ) : Label n → Plane
  | .inl i => if i = 2 then point 2 3 else point 2 0
  | .inr i => point (3 + (i.val : ℝ)) 2

def r (n : ℕ) : Label n → ℝ
  | .inl i => if i = 2 then 1 else 2
  | .inr i => 1 + (i.val : ℝ)

def keys (n : ℕ) : Finset Key := Finset.univ.image (fun i => (z n i, (r n i)^2))

def tape (n : ℕ) : List Input.Row :=
  Input.rows Finset.univ (fun i => (z n i, r n i)) (fun _ => 1) (fun _ => 1)

theorem keys_card (n : ℕ) : (keys n).card = n+2 := by
  classical
  let k₀ : Key := (point 2 0, (2 : ℝ)^2)
  let k₂ : Key := (point 2 3, (1 : ℝ)^2)
  let extra : Fin n → Key := fun i => (point (3 + (i.val : ℝ)) 2, (1 + (i.val : ℝ))^2)
  let E := Finset.univ.image extra
  have hkeys : keys n = insert k₀ (insert k₂ E) := by
    ext k
    constructor
    · intro hk
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hk
      cases i with
      | inl i =>
        fin_cases i
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      | inr i =>
        exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))
    · intro hk
      apply Finset.mem_image.mpr
      rcases Finset.mem_insert.mp hk with rfl | hk
      · exact ⟨Sum.inl 0, Finset.mem_univ _, rfl⟩
      rcases Finset.mem_insert.mp hk with rfl | hk
      · exact ⟨Sum.inl 2, Finset.mem_univ _, rfl⟩
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hk
      exact ⟨Sum.inr i, Finset.mem_univ _, rfl⟩
  have hne : k₀ ≠ k₂ := by
    intro h
    have hy := congrArg (fun k : Key => k.1 1) h
    norm_num [k₀, k₂, point] at hy
  have hx {k : Key} (hk : k.1 0 = 2) : k ∉ E := by
    intro h
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h
    change 3 + (i.val : ℝ) = 2 at hk
    linarith [Nat.cast_nonneg (α := ℝ) i.val]
  have hi : Function.Injective extra := by
    intro i j h
    have hx := congrArg (fun k : Key => k.1 0) h
    change 3 + (i.val : ℝ) = 3 + (j.val : ℝ) at hx
    apply Fin.ext
    exact_mod_cast (add_left_cancel hx)
  have h₀ : k₀ ∉ insert k₂ E := by simp [hne, hx (k := k₀) rfl]
  have h₂ : k₂ ∉ E := hx rfl
  rw [hkeys, Finset.card_insert_of_notMem h₀, Finset.card_insert_of_notMem h₂]
  simp [E, Finset.card_image_of_injective _ hi]

theorem positive (n : ℕ) (i : Label n) : 0 < r n i := by
  cases i with
  | inl i =>
    change (0 : ℝ) < if i = 2 then 1 else 2
    split <;> norm_num
  | inr i =>
    change (0 : ℝ) < 1 + (i.val : ℝ)
    positivity

private theorem dist_sq_coords (p q : Plane) :
    dist p q ^ 2 = (p 0 - q 0)^2 + (p 1 - q 1)^2 := by
  rw [dist_eq_norm, norm_sq_plane]
  simp only [PiLp.sub_apply]

private theorem common_rim (n : ℕ) (i : Label n) : dist (point 2 2) (z n i) = r n i := by
  apply (sq_eq_sq₀ dist_nonneg (positive n i).le).mp
  rw [dist_sq_coords]
  cases i with
  | inl i => fin_cases i <;> norm_num [z, r, point]
  | inr i =>
    change (2 - (3 + (i.val : ℝ)))^2 + (2 - 2)^2 = (1 + (i.val : ℝ))^2
    ring

private def contrib (n : ℕ) (x : Plane) (i : Label n) : ℝ :=
  if dist x (z n i) < r n i then 1 else if dist x (z n i) = r n i then 1 + 1 else 1

private theorem contrib_le (n : ℕ) (x : Plane) (i : Label n) : contrib n x i ≤ 2 := by
  unfold contrib
  split <;> norm_num
  split <;> norm_num

private theorem contrib_eq (n : ℕ) (x : Plane) (i : Label n) :
    contrib n x i = 2 ↔ dist x (z n i) = r n i := by
  by_cases h : dist x (z n i) = r n i
  · simp [contrib, h, one_add_one_eq_two]
  · by_cases hlt : dist x (z n i) < r n i <;> norm_num [contrib, h, hlt]

private theorem full_depth (n : ℕ) :
    Radius.depth Finset.univ (z n) (r n) (fun _ => 1) (fun _ => 1) (point 2 2) =
      2*((n:ℝ)+3) := by
  change (∑ i : Label n, contrib n (point 2 2) i) = 2*((n:ℝ)+3)
  simp_rw [(contrib_eq n (point 2 2) _).mpr (common_rim n _)]
  simp [Label, Fintype.card_sum]
  ring

private theorem rim_unique (n : ℕ) (x : Plane)
    (h : ∀ i, dist x (z n i) = r n i) : x = point 2 2 := by
  have h₀ := congrArg (fun y : ℝ => y^2) (h (Sum.inl 0))
  have h₂ := congrArg (fun y : ℝ => y^2) (h (Sum.inl 2))
  change dist x (point 2 0)^2 = (2 : ℝ)^2 at h₀
  change dist x (point 2 3)^2 = (1 : ℝ)^2 at h₂
  rw [dist_sq_coords] at h₀ h₂
  change (x 0 - 2)^2 + (x 1 - 0)^2 = (2 : ℝ)^2 at h₀
  change (x 0 - 2)^2 + (x 1 - 3)^2 = (1 : ℝ)^2 at h₂
  have hy : x 1 = 2 := by nlinarith only [h₀, h₂]
  have hx : x 0 = 2 := by
    rw [hy] at h₀
    by_contra hne
    nlinarith only [h₀, sq_pos_of_ne_zero (sub_ne_zero.mpr hne)]
  ext i
  fin_cases i
  · exact hx
  · exact hy

private theorem unique_best (n : ℕ) {x : Plane}
    (hmax : ∀ y, Radius.depth Finset.univ (z n) (r n) (fun _ => 1) (fun _ => 1) y ≤
      Radius.depth Finset.univ (z n) (r n) (fun _ => 1) (fun _ => 1) x) : x = point 2 2 := by
  have hle (i : Label n) (_ : i ∈ Finset.univ) : contrib n x i ≤ contrib n (point 2 2) i := by
    rw [(contrib_eq n (point 2 2) i).mpr (common_rim n i)]
    exact contrib_le n x i
  have hmax' : (∑ i : Label n, contrib n (point 2 2) i) ≤ ∑ i : Label n, contrib n x i :=
    hmax (point 2 2)
  have hs := le_antisymm (Finset.sum_le_sum hle) hmax'
  have he := (Finset.sum_eq_sum_iff_of_le hle).mp hs
  exact rim_unique n x fun i => (contrib_eq n x i).mp <|
    (he i (Finset.mem_univ i)).trans ((contrib_eq n (point 2 2) i).mpr (common_rim n i))

theorem winner (n : ℕ) {L : List Input.Row} (hl : L.Perm (tape n)) :
    ∃ t ≤ Radius.clock * (n+4)^2, ∀ j ≥ t,
      Radius.solver.output (Radius.solver.step^[j] (Store.start L)) =
        some (point 2 2, 2*((n:ℝ)+3)) := by
  obtain ⟨x, hmax, hrun⟩ := Radius.indexed Finset.univ (z n) (r n) (fun _ => 1) (fun _ => 1)
    (fun i _ => positive n i) (fun _ _ => ⟨zero_le_one, zero_le_one⟩)
  obtain ⟨t, ht, hout, _⟩ := hrun hl
  rw [unique_best n hmax, full_depth] at hout
  rw [Finset.card_univ, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin,
    show 3+n+1 = n+4 by omega] at ht
  exact ⟨t, ht, hout⟩

def cutoff := Stopped.program.param.ρ

-- A decrease in the program counter rules out an off-ROM state at
-- the second address: the first would then already have been stuck.
private theorem before_output (M : Device 15 2) (s : Store 15 2)
    {i j t : ℕ} {a : Answer} (hij : i < j)
    (hlt : (M.step^[j] s).pc < (M.step^[i] s).pc)
    (ho : ∀ k ≥ t, M.output (M.step^[k] s) = some a) : j < t := by
  by_contra! h
  have hout := ho j h
  have hex : M.rom.length ≤ (M.step^[j] s).pc := by
    by_contra hh
    rw [Device.output,ite_eq_right hh] at hout
    contradiction
  have hfix : M.step (M.step^[i] s) = M.step^[i] s := by
    rw [Device.step,List.getElem?_eq_none (hex.trans hlt.le)]
  have he : M.step^[j] s = M.step^[i] s := by
    rw [← Nat.sub_add_cancel hij.le,Function.iterate_add_apply]
    exact Function.iterate_fixed hfix _
  exact hlt.ne (congrArg Store.pc he)

private theorem visit_lt_split (ρ a : ℕ) :
    a + (Dfs.layout ρ).visit < a + (Dfs.layout ρ).split := by
  simp only [Dfs.layout,Dfs.labels]
  omega

/-- In the same trace, split, return to the child visitor, and halt
with twice the original number of labels. No evaluation of the large
fixed ratio is needed. -/
theorem cutoff_trace {L : List Input.Row} (hl : L.Perm (tape (cutoff-2))) :
    let M := Radius.solver
    let l := Dfs.layout cutoff
    let state := fun i => M.step^[i] (Store.start L)
    L.length = cutoff+1 ∧ (keys (cutoff-2)).card = cutoff ∧
      ∃ i j t : ℕ, i < j ∧ j < t ∧ t ≤ Radius.clock * (cutoff+2)^2 ∧
        (state i).pc = 20 + l.split ∧ (state j).pc = 20 + l.visit ∧
        ∀ k ≥ t, M.output (state k) = some (point 2 2, 2*((cutoff:ℝ)+1)) := by
  let n := cutoff-2
  have hr : 2 ≤ cutoff := Stopped.program.param.ratio
  have hcard : (keys n).card = cutoff := (keys_card n).trans (Nat.sub_add_cancel hr)
  have hlen : L.length = cutoff+1 := by
    rw [hl.length_eq,tape,Input.rows,List.length_map,Finset.length_toList,
      Finset.card_univ,Fintype.card_sum,Fintype.card_fin,Fintype.card_fin]
    omega
  obtain ⟨i,j,hij,hi,hj⟩ := Radius.root_split Finset.univ (z n) (r n) (fun _ => 1)
    (fun _ => 1) hl (fun u _ => positive n u) hcard.ge
  obtain ⟨t,ht,ho⟩ := winner n hl
  have hn : n+2 = cutoff := Nat.sub_add_cancel hr
  rw [show n+4 = cutoff+2 by omega] at ht
  have hv : (n:ℝ)+3 = (cutoff:ℝ)+1 := by
    exact_mod_cast (show n+3 = cutoff+1 by omega)
  rw [hv] at ho
  have hjt := before_output Radius.solver (Store.start L) hij
    (hj.trans_lt ((visit_lt_split _ _).trans_eq hi.symm)) ho
  dsimp only [cutoff] at ht ⊢
  exact ⟨hlen,hcard,i,j,t,hij,hjt,ht,hi,hj,ho⟩

/-- The sorted prefix charges all labels, but the cutting phase charges
only the distinct rims. The duplicated rim still contributes twice. -/
theorem fast_cutoff_trace {L : List Input.Row} (hl : L.Perm (tape (cutoff-2))) :
    let M := Fast.solver
    let l := Dfs.layout cutoff
    let state := fun i => M.step^[i] (Store.start L)
    (Fast.block L).data.length = cutoff ∧
      ∃ i j t : ℕ, i < j ∧ j < t ∧
        t ≤ Fast.factor * Fast.bill (cutoff+1) + Dfs.clock * (cutoff+1)^2 ∧
        (state i).pc = Fast.code.length + l.split ∧ (state j).pc = Fast.code.length + l.visit ∧
        (∀ k ≥ t, M.output (state k) = some (point 2 2, 2*((cutoff:ℝ)+1))) ∧
        ∀ k, (state k).width ≤ Fast.words * (cutoff+2) := by
  let n := cutoff-2
  have hr : 2 ≤ cutoff := Stopped.program.param.ratio
  have hn : n+2 = cutoff := Nat.sub_add_cancel hr
  have hcard : (keys n).card = cutoff := (keys_card n).trans hn
  have ha : (Finset.univ : Finset (Label n)).card = cutoff+1 := by
    rw [Finset.card_univ,Fintype.card_sum,Fintype.card_fin,Fintype.card_fin]
    omega
  have hlen : (Fast.block L).data.length = cutoff := by
    rw [← (Fast.block L).keys_card,
      (Fast.block_spec Finset.univ (z n) (r n) (fun _ => 1) (fun _ => 1) hl).1]
    exact hcard
  obtain ⟨i,j,hij,hi,hj⟩ := Fast.root_split Finset.univ (z n) (r n) (fun _ => 1)
    (fun _ => 1) hl (fun u _ => positive n u) hcard.ge
  obtain ⟨x,hmax,hrun⟩ := Fast.indexed Finset.univ (z n) (r n) (fun _ => 1) (fun _ => 1)
    (fun u _ => positive n u) (fun _ _ => ⟨zero_le_one, zero_le_one⟩)
  obtain ⟨t,ht,ho,hw⟩ := hrun hl
  have hv : (n:ℝ)+3 = (cutoff:ℝ)+1 := by exact_mod_cast (show n+3 = cutoff+1 by omega)
  rw [unique_best n hmax,full_depth,hv] at ho
  unfold keys at hcard
  rw [hcard,ha] at ht
  rw [ha,show cutoff+1+1 = cutoff+2 by omega] at hw
  have hjt := before_output Fast.solver (Store.start L) hij
    (hj.trans_lt ((visit_lt_split _ _).trans_eq hi.symm)) ho
  dsimp only [cutoff] at ht hw ⊢
  exact ⟨hlen,i,j,t,hij,hjt,ht,hi,hj,ho,hw⟩

end
end MaxCover.CuttingSpec
