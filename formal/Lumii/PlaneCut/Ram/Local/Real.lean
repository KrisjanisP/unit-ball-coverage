import Lumii.PlaneCut.Ram.Local

/-!
On one path each scalar is a numerical expression, each test has
settled, and each counter used for unrolling has a fixed value.
The numerical expressions need agree only on a member of the path.
-/

namespace Lumii.PlaneCut.Ram.Local
noncomputable section
open Generator Filter

variable {E : Env} (p : Path E)

def Number (f : E.Dom → ℝ) := ∃ e : Expr E.n, ∀ᶠ x in p.F, e.val (E.read x) = f x
def Settled (q : E.Dom → Prop) := (∀ᶠ x in p.F, q x) ∨ ∀ᶠ x in p.F, ¬ q x
def Frozen {α : Type*} (f : E.Dom → α) := ∃ a : α, ∀ᶠ x in p.F, f x = a

variable {p} {f g : E.Dom → ℝ} {a b : E.Dom → Prop} {α : Type*}

theorem Number.congr (hf : Number p f) (h : ∀ᶠ x in p.F, f x = g x) : Number p g := by
  obtain ⟨e,he⟩ := hf
  exact ⟨e,by filter_upwards [he,h] with _ hx hy using hx.trans hy⟩

theorem Frozen.congr {u v : E.Dom → α} (hu : Frozen p u) (h : ∀ᶠ x in p.F, u x = v x) :
    Frozen p v := by
  obtain ⟨a,ha⟩ := hu
  exact ⟨a,by filter_upwards [ha,h] with _ hx hy using hy.symm.trans hx⟩

theorem Settled.congr (ha : Settled p a) (h : ∀ᶠ x in p.F, a x ↔ b x) : Settled p b := by
  rcases ha with ha|ha
  · exact Or.inl (by filter_upwards [ha,h] with _ hx hy using hy.mp hx)
  · exact Or.inr (by filter_upwards [ha,h] with _ hx hy using mt hy.mpr hx)

theorem Settled.not (ha : Settled p a) : Settled p (fun x => ¬a x) := by
  rcases ha with h|h
  · exact Or.inr (h.mono fun _ hx => not_not.mpr hx)
  · exact Or.inl h

theorem Settled.and (ha : Settled p a) (hb : Settled p b) :
    Settled p (fun x => a x ∧ b x) := by
  rcases ha with ha|ha
  · rcases hb with hb|hb
    · exact Or.inl (ha.and hb)
    · exact Or.inr (hb.mono fun _ h q => h q.2)
  · exact Or.inr (ha.mono fun _ h q => h q.1)

theorem Settled.or (ha : Settled p a) (hb : Settled p b) :
    Settled p (fun x => a x ∨ b x) := by
  exact (ha.not.and hb.not).not.congr (Eventually.of_forall fun _ => by tauto)

theorem Settled.imp (ha : Settled p a) (hb : Settled p b) :
    Settled p (fun x => a x → b x) :=
  (ha.not.or hb).congr (Eventually.of_forall fun _ => by tauto)

theorem Settled.const (p : Path E) (q : Prop) : Settled p (fun _ => q) := by
  by_cases h : q
  · exact Or.inl (Eventually.of_forall fun _ => h)
  · exact Or.inr (Eventually.of_forall fun _ => h)

theorem Frozen.const (p : Path E) (a : α) : Frozen p (fun _ => a) :=
  ⟨a,Eventually.of_forall fun _ => rfl⟩

theorem Frozen.map {β : Type*} {u : E.Dom → α} (h : Frozen p u) (f : α → β) :
    Frozen p (fun x => f (u x)) := by
  obtain ⟨a,ha⟩ := h
  exact ⟨f a,ha.mono fun _ h => congrArg f h⟩

theorem Settled.decide [∀ x, Decidable (a x)] (ha : Settled p a) :
    Frozen p (fun x => decide (a x)) := by
  rcases ha with ha|ha
  · exact ⟨true,ha.mono fun _ h => decide_eq_true h⟩
  · exact ⟨false,ha.mono fun _ h => decide_eq_false h⟩

theorem Number.load (p : Path E) (i : Fin E.n) : Number p (fun x => E.read x i) :=
  ⟨.load i,Eventually.of_forall fun _ => rfl⟩

theorem Number.zero (p : Path E) : Number p (fun _ => 0) :=
  ⟨.zero,Eventually.of_forall fun _ => rfl⟩
theorem Number.one (p : Path E) : Number p (fun _ => 1) :=
  ⟨.one,Eventually.of_forall fun _ => rfl⟩

theorem Number.add (hf : Number p f) (hg : Number p g) : Number p (fun x => f x + g x) := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  exact ⟨a.add b,by filter_upwards [ha,hb] with x h k; simp only [Expr.val,h,k]⟩

theorem Number.sub (hf : Number p f) (hg : Number p g) : Number p (fun x => f x - g x) := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  exact ⟨a.sub b,by filter_upwards [ha,hb] with x h k; simp only [Expr.val,h,k]⟩

theorem Number.mul (hf : Number p f) (hg : Number p g) : Number p (fun x => f x * g x) := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  exact ⟨a.mul b,by filter_upwards [ha,hb] with x h k; simp only [Expr.val,h,k]⟩

theorem Number.div (hf : Number p f) (hg : Number p g) : Number p (fun x => f x / g x) := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  exact ⟨a.div b,by filter_upwards [ha,hb] with x h k; simp only [Expr.val,h,k]⟩

theorem Number.sqrt (hf : Number p f) : Number p (fun x => Real.sqrt (f x)) := by
  obtain ⟨a,ha⟩ := hf
  exact ⟨a.root,by filter_upwards [ha] with x h; simp only [Expr.val,h]⟩

theorem Number.pow (hf : Number p f) (m : ℕ) : Number p (fun x => f x ^ m) := by
  induction m with
  | zero => simpa only [pow_zero] using Number.one p
  | succ m ih => simpa only [pow_succ] using ih.mul hf

theorem Number.nat (p : Path E) (n : ℕ) : Number p (fun _ => (n:ℝ)) := by
  induction n with
  | zero => simpa only [Nat.cast_zero] using Number.zero p
  | succ n ih => simpa only [Nat.cast_succ] using ih.add (Number.one p)

theorem Number.two (p : Path E) : Number p (fun _ => 2) := by
  simpa only [one_add_one_eq_two] using (Number.one p).add (Number.one p)

theorem Frozen.cast {u : E.Dom → ℕ} (h : Frozen p u) : Number p (fun x => (u x:ℝ)) := by
  obtain ⟨a,ha⟩ := h
  exact (Number.nat p a).congr (ha.mono fun _ h => congrArg Nat.cast h.symm)

theorem Number.le (hf : Number p f) (hg : Number p g) : Settled p (fun x => f x ≤ g x) := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  have h : Settled p (fun x => (a.weak b).yes (E.read x)) := p.decides _
  exact h.congr (by filter_upwards [ha,hb] with x u v; simp only [Expr.yes_weak,u,v])

theorem Number.lt (hf : Number p f) (hg : Number p g) : Settled p (fun x => f x < g x) :=
  (hg.le hf).not.congr (Eventually.of_forall fun _ => not_le)

theorem Number.eq (hf : Number p f) (hg : Number p g) : Settled p (fun x => f x = g x) :=
  ((hf.le hg).and (hg.le hf)).congr (Eventually.of_forall fun _ => le_antisymm_iff.symm)

theorem Number.ite [∀ x, Decidable (a x)] (ha : Settled p a) (hf : Number p f) (hg : Number p g) :
    Number p (fun x => if a x then f x else g x) := by
  rcases ha with h|h
  · exact hf.congr (h.mono fun _ hx => (ite_eq_left hx).symm)
  · exact hg.congr (h.mono fun _ hx => (ite_eq_right hx).symm)

end
end Lumii.PlaneCut.Ram.Local
