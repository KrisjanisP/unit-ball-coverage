import Lumii.PlaneCut.Ram.Device

/-!
Sequential blocks in an arbitrary surrounding program. `Fits` verifies
the addresses in ROM; `Line` checks fall-through within a block and
allows its last instruction to branch.
-/

namespace Lumii.PlaneCut.Ram.Device
noncomputable section
variable {r s : ℕ} {M : Device r s} {a : ℕ} {p q : List (Op r s)}

def Fits (M : Device r s) (a : ℕ) (p : List (Op r s)) : Prop :=
  p <+: M.rom.drop a

theorem fits_rom (M : Device r s) : M.Fits 0 M.rom := by
  simp [Fits]

theorem Fits.left (h : M.Fits a (p ++ q)) : M.Fits a p :=
  (List.prefix_append p q).trans h

theorem Fits.right (h : M.Fits a (p ++ q)) : M.Fits (a+p.length) q := by
  obtain ⟨t,ht⟩ := h
  refine ⟨t,?_⟩
  rw [← List.drop_drop,← ht,List.append_assoc,List.drop_left]

theorem Fits.get (h : M.Fits a p) {i : ℕ} {op : Op r s} (e : p[i]? = some op) :
    M.rom[a+i]? = some op := by
  obtain ⟨t,ht⟩ := h
  have hi : i < p.length := (List.getElem?_eq_some_iff.mp e).choose
  rw [← List.getElem?_drop,← ht,List.getElem?_append_left hi,e]

theorem Fits.single {op : Op r s} (h : M.Fits a [op]) (x : Store r s) (hx : x.pc = a) :
    M.step x = act op x := by
  have he : M.rom[a]? = some op := h.get (i := 0) rfl
  rw [step,hx,he]

def Line (x : Store r s) : List (Op r s) → Store r s → Prop
  | [], y => x = y
  | op :: p, y => (p = [] ∨ (act op x).pc = x.pc+1) ∧ Line (act op x) p y

theorem Fits.line (h : M.Fits a p) {x y : Store r s} (hx : x.pc = a)
    (hl : Line x p y) : M.step^[p.length] x = y := by
  induction p generalizing a x with
  | nil => exact hl
  | cons op p ih =>
    have hp : M.Fits a ([op] ++ p) := h
    rw [List.length_cons,Function.iterate_succ_apply,hp.left.single x hx]
    rw [Line] at hl
    rcases hl.1 with hnil | he
    · subst p; exact hl.2
    · exact ih hp.right (he.trans (congrArg (· + 1) hx)) hl.2

theorem Fits.scalar {code : List (Inst r)}
    (h : M.Fits a (code.map Op.scalar)) {x : Store r s} (hx : x.pc = a)
    (p : List (Inst r)) (hp : p <+: code) (t : List ℝ) (ht : run x.reg p x.data = some t) :
    M.step^[p.length] x = {x with pc := a + p.length,data := t} := by
  subst a
  apply M.segment x code _ p hp t ht
  intro i op hi
  apply h.get
  rw [List.getElem?_map,hi,Option.map_some]

end
end Lumii.PlaneCut.Ram.Device
