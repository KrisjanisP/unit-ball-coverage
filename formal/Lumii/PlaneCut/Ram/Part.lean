import Lumii.PlaneCut.Ram.Rewrite.Link

/-!
Relocatable ROM segments. The length of a segment is independent of
both its address and its continuation. Arguments and results are on
the four stacks; all registers may be used for scratch.
-/

namespace Lumii.PlaneCut.Ram
noncomputable section
open Device Scan Control Rewrite

structure Part where
  size : ℕ
  code : ℕ → ℕ → List Ins
  length : ∀ a b, (code a b).length = size

namespace Part

def seq (p q : Part) : Part where
  size := p.size + q.size
  code a b := p.code a (a+p.size) ++ q.code (a+p.size) b
  length a b := by rw [List.length_append,p.length,q.length]

def Runs (p : Part) (x y : Stacks) (t b : ℕ) :=
  ∀ ⦃M : Machine⦄ ⦃a z : ℕ⦄, M.Fits a (p.code a z) → ∀ v : Fin 15 → ℝ,
    ∃ w, Trip M.step Store.width (x.store a v) (y.store z w) t b

variable {p q : Part} {x y z : Stacks} {t u b c : ℕ}

theorem Runs.mono (h : p.Runs x y t b) (ht : t ≤ u) (hb : b ≤ c) : p.Runs x y u c := by
  intro M a i hf v
  obtain ⟨w,hw⟩ := h hf v
  exact ⟨w,hw.mono ht hb⟩

theorem Runs.join (h : p.Runs x y t b) (g : q.Runs y z u c) :
    (p.seq q).Runs x z (t+u) (max b c) := by
  intro M a i hf v
  change M.Fits a (p.code a (a+p.size) ++ q.code (a+p.size) i) at hf
  obtain ⟨w,hw⟩ := h hf.left v
  have hr := hf.right
  rw [p.length] at hr
  obtain ⟨r,hr⟩ := g hr w
  exact ⟨r,hw.join hr⟩

variable {ι : Type} [DecidableEq ι]

def localCode (r : ι → Rule ι) (I : List ι) : Part where
  size := volume r I
  code a b := Rewrite.code r (fun _ => b) a I
  length _ _ := Rewrite.code_length ..

theorem local_run {r : ι → Rule ι} {live : ι → Prop} {i j : ι} {I : List ι}
    (hd : ∀ l, live l → l ∈ i::I) (hj : j ∉ i::I) (h : Exec r live i x j y t b) :
    (localCode r (i::I)).Runs x y (volume r (i::I)*t) (20+b+volume r (i::I)) := by
  intro M a k hf v
  have he := Rewrite.compile (a := a) (M := M) (ext := fun _ => k) hf hd h v
  dsimp only at he
  rw [external hj,address,ite_eq_left rfl] at he
  exact he

/-- A single prefix computation, with direct transfer to the continuation. -/
def line (r : Rule Unit) : Part where
  size := r.size
  code a b := r.code (fun _ => b) a
  length _ _ := Rule.code_length ..

theorem line_run (r : Rule Unit) (x y s : Stacks) (hx : r.matchesInput x)
    (he : r.eval x = ((),y)) :
    (line r).Runs (x.join s) (y.join s) (line r).size (20+(x.join s).size+(line r).size) := by
  intro M a b hf v
  obtain ⟨k,hk,w,hw⟩ := Rule.code_eq (r := r) (addr := fun _ => b) hf hx v s
  rw [he] at hw
  refine ⟨w,(M.trip_of_eq hw).mono hk ?_⟩
  rw [Quad.width]
  exact Nat.add_le_add_left hk _

end Part
end
end Lumii.PlaneCut.Ram
