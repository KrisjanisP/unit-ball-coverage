import Lumii.PlaneCut.Ram.Probe
import Lumii.PlaneCut.Ram.Words

/-!
One fixed program per row of a child scan. No test or score is an
instruction: the code returns the conflict bit and probe contribution
on the stack. The controller discards the contribution of a retained row.
-/

open Lumii.SphereChart
namespace Lumii.PlaneCut.Ram
noncomputable section
open Direct Input

namespace Expr
variable {m n : ℕ}

def plug (f : Fin m → Expr n) : Expr m → Expr n
  | .load i => f i
  | .zero => .zero
  | .one => .one
  | .add x y => .add (plug f x) (plug f y)
  | .sub x y => .sub (plug f x) (plug f y)
  | .mul x y => .mul (plug f x) (plug f y)
  | .div x y => .div (plug f x) (plug f y)
  | .root x => .root (plug f x)
  | .le x y a b => .le (plug f x) (plug f y) (plug f a) (plug f b)

theorem val_plug (f : Fin m → Expr n) (e : Expr m) (v : Fin n → ℝ) :
    (e.plug f).val v = e.val (fun i => (f i).val v) := by
  induction e <;> simp only [plug,val, *]

theorem relabel (f : Fin m → Fin n) (e : Expr m) :
    (e.plug (.load ∘ f)).code.length = e.code.length ∧ (e.plug (.load ∘ f)).peak = e.peak := by
  simp only [code_length]
  induction e <;> simp_all only [plug,Function.comp_apply,steps,peak,and_self]

end Expr

namespace Bundle

def input (c : Cell) (r : Row) : Fin 15 → ℝ := Fin.append (cellWords c) (rowWords r)

def slot (i : Fin 13) : Fin 15 := i.castLE (by decide)

def bit := Conflict.test.plug (Expr.load ∘ slot)

def wires : Fin 7 → Expr 15 :=
  ![.load 10, .load 11, .load 12, .load 13, .load 14,
    Conflict.first.plug (.load ∘ slot),Conflict.second.plug (.load ∘ slot)]

def fee := payExpr.plug wires

/-- The first output remains on the stack throughout the second program. -/
def code := bit.code ++ fee.code

theorem conflict_input (c : Cell) (r : Row) :
    (fun i => (Expr.load (slot i)).val (input c r)) = Conflict.input c.expand r.key := by
  funext i; fin_cases i <;> rfl

theorem pay_input (c : Cell) (r : Row) :
    (fun i => (wires i).val (input c r)) =
      payInput r (Conflict.probe c.expand r.key) := by
  funext i
  fin_cases i <;> try rfl
  · change (Conflict.first.plug (.load ∘ slot)).val _ = Conflict.first.compute _
    rw [Expr.val_plug,Expr.compute_eq]; exact congrArg Conflict.first.val (conflict_input c r)
  · change (Conflict.second.plug (.load ∘ slot)).val _ = Conflict.second.compute _
    rw [Expr.val_plug,Expr.compute_eq]; exact congrArg Conflict.second.val (conflict_input c r)

theorem run_spec (c : Cell) (r : Row) :
    run (input c r) code [] = some [pay r (Conflict.probe c.expand r.key),
      Conflict.test.compute (Conflict.input c.expand r.key)] := by
  have hb : bit.val (input c r) = Conflict.test.val (Conflict.input c.expand r.key) := by
    rw [bit,Expr.val_plug]; exact congrArg Conflict.test.val (conflict_input c r)
  simp only [code,run_append,Expr.run_code,Option.bind_some,hb,fee,Expr.val_plug,pay_input,
    pay,Expr.compute_eq]

theorem code_length : code.length = 5252 := by
  have hf : fee.code.length = 287 := by rw [Expr.code_length]; decide
  rw [code,List.length_append,bit,(Expr.relabel slot _).1,Conflict.test_size,hf]

theorem prefix_spec (v : Fin 15 → ℝ) (p : List (Inst 15)) (hp : p <+: code) :
    ∃ t, run v p [] = some t ∧ t.length ≤ 54 := by
  rcases List.prefix_or_prefix_of_prefix hp (List.prefix_append bit.code fee.code) with h | h
  · simpa only [bit,(Expr.relabel slot _).2,Conflict.test_peak,List.length_nil,zero_add] using
      bit.peak_spec v [] p h
  · obtain ⟨q,rfl⟩ := h
    have hq : q <+: fee.code := (List.prefix_self_append_iff).mp hp
    obtain ⟨t,he,ht⟩ := fee.peak_spec v [bit.val v] q hq
    refine ⟨t,by rw [run_append,Expr.run_code]; exact he,ht.trans ?_⟩
    change 1 + fee.peak ≤ 54
    decide

end Bundle
end
end Lumii.PlaneCut.Ram
