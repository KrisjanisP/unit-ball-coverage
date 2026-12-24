import Lumii.PlaneCut.Control.Runs
import Lumii.PlaneCut.Control.Encoding
import Lumii.PlaneCut.Ram.Step
import Lumii.PlaneCut.Ram.Bundle

/-!
An instruction-level refinement of the child scans. The grouping,
split and leaf routines are still local calls. Other transitions either
execute a single scalar instruction, update a row buffer, or manage
the DFS control stack. The immutable program is shared by all rows.
-/

namespace Lumii.PlaneCut.Control
noncomputable section
open Input Direct Ram

structure CPU where
  state : State
  pc : ℕ
  data : List ℝ

namespace CPU

def load (s : State) : CPU := ⟨s,0,[]⟩

/-- A program counter, a stack length, the stack itself, and the full
serialized traversal state. -/
def words (x : CPU) := (x.pc : ℝ) :: (x.data.length : ℝ) :: (x.data ++ encode x.state)

theorem words_injective : Function.Injective words := by
  rintro ⟨s,i,a⟩ ⟨t,j,b⟩ h
  simp only [words,List.cons.injEq,Nat.cast_inj] at h
  obtain ⟨rfl,hl,he⟩ := h
  obtain ⟨rfl,hs⟩ := List.append_inj he hl
  rw [encode_injective hs]

def width (x : CPU) := x.words.length

theorem width_eq (x : CPU) : x.width = size x.state + x.data.length + 2 := by
  simp only [width,words,List.length_cons,List.length_append,encode_length]
  omega

theorem load_width (s : State) : (load s).width = size s + 2 := by
  rw [width_eq]; rfl

private def issue (v : Fin 15 → ℝ) (x : CPU) (out : List ℝ → CPU) : CPU :=
  match Bundle.code[x.pc]? with
  | none => out x.data
  | some op =>
    match run v [op] x.data with
    | none => x
    | some t => ⟨x.state,x.pc+1,t⟩

/-- The default transition is used outside the arithmetic phase of a scan. -/
def cycle (P : Program) : CPU → CPU
  | ⟨(.flow c false ⟨A,r::L,e,h⟩,S),i,t⟩ =>
    let s : State := (.flow c false ⟨A,r::L,e,h⟩,S)
    issue (Bundle.input c r) ⟨s,i,t⟩ fun data =>
      match data with
      | [fee,ok] =>
        if 1 ≤ ok then
          load (.flow c false ⟨r::A,L,e,by simpa only [List.reverse_cons,List.append_assoc,
            List.singleton_append] using h⟩,S)
        else
          load (.flow c false ⟨A,L,e+fee,
            h.sublist ((List.Sublist.cons r (List.Sublist.refl L)).append_left A.reverse |>.map _)⟩,S)
      | _ => ⟨s,i,t⟩
  | ⟨s,_,_⟩ => load (tick P s)

variable (P : Program)

private theorem tick_no_start (s : State) (L : List Row) : (tick P s).1 ≠ .start L := by
  fun_cases tick P s <;> simp [halt]

/-- No traversal transition can call the startup routine again. -/
theorem no_start (x : CPU) (L : List Row) : (cycle P x).state.1 ≠ .start L := by
  fun_cases cycle P x
  · simp only [issue]
    split
    · split
      · split <;> simp [load]
      · simp
    · split <;> simp
  · exact tick_no_start P _ _

/-- Intermediate instruction steps preserve the suspended frames and
stay in the same child scan. -/
theorem cycle_cases (x : CPU) :
    (cycle P x).state = tick P x.state ∨ ∃ c a b S,
      x.state = (.flow c false a,S) ∧ (cycle P x).state = (.flow c false b,S) := by
  fun_cases cycle P x
  · right
    simp only [issue]
    split
    · split
      · split <;> exact ⟨_,_,_,_,rfl,rfl⟩
      · exact ⟨_,_,_,_,rfl,rfl⟩
    · split <;> exact ⟨_,_,_,_,rfl,rfl⟩
  · exact Or.inl rfl

private theorem scalar_cycle (c : Cell) (A : List Row) (r : Row) (L : List Row) (e : ℝ)
    (h : ((A.reverse ++ (r::L)).map Row.key).Nodup) (S : List Frame) :
    let x : State := (.flow c false ⟨A,r::L,e,h⟩,S)
    ∀ i u v op, Bundle.code[i]? = some op → run (Bundle.input c r) [op] u = some v →
      cycle P ⟨x,i,u⟩ = ⟨x,i+1,v⟩ := by
  intro x i u v op hi hu
  simp only [x,cycle,issue,hi,hu]

private theorem finish_cycle (c : Cell) (A : List Row) (r : Row) (L : List Row) (e : ℝ)
    (h : ((A.reverse ++ (r::L)).map Row.key).Nodup) (S : List Frame) :
    let x : State := (.flow c false ⟨A,r::L,e,h⟩,S)
    cycle P ⟨x,Bundle.code.length,[pay r (Conflict.probe c.expand r.key),
      Conflict.test.compute (Conflict.input c.expand r.key)]⟩ = load (tick P x) := by
  have hend : Bundle.code[Bundle.code.length]? = none := List.getElem?_eq_none le_rfl
  simp only [cycle,issue,hend,tick,Conflict.check,decide_eq_true_eq,Row.pay]
  split <;> rfl

/-- One read takes exactly one pass through the fixed code and one
commit. All intermediate program counters and stacks are covered. -/
theorem read_spec (c : Cell) (A : List Row) (r : Row) (L : List Row) (e : ℝ)
    (h : ((A.reverse ++ (r::L)).map Row.key).Nodup) (S : List Frame) :
    let x : State := (.flow c false ⟨A,r::L,e,h⟩,S)
    (cycle P)^[5253] (load x) = load (tick P x) ∧
      ∀ i ≤ 5252, ∃ t, run (Bundle.input c r) (Bundle.code.take i) [] = some t ∧
        (cycle P)^[i] (load x) = ⟨x,i,t⟩ ∧ t.length ≤ 54 := by
  intro x
  have execute := run_iterate (Bundle.input c r) Bundle.code (cycle P) (fun i t => ⟨x,i,t⟩)
    (scalar_cycle P c A r L e h S)
  constructor
  · have eq := execute _ (List.prefix_refl _) [] _ (Bundle.run_spec c r)
    rw [show 5253 = Bundle.code.length + 1 by rw [Bundle.code_length],
      Function.iterate_succ_apply']
    exact (congrArg (cycle P) eq).trans (finish_cycle P c A r L e h S)
  · intro i hi
    have hp := List.take_prefix i Bundle.code
    obtain ⟨t,he,ht⟩ := Bundle.prefix_spec (Bundle.input c r) _ hp
    have eq := execute _ hp [] _ he
    rw [List.length_take,Bundle.code_length,min_eq_left hi] at eq
    exact ⟨t,he,eq,ht⟩

private theorem single (x : State) (h : cycle P (load x) = load (tick P x)) :
    Trip (cycle P) width (load x) (load (tick P x)) 5253
      (max (size x) (size (tick P x))+56) := by
  refine ⟨1,by decide,h,?_⟩
  intro i hi
  interval_cases i <;> simp only [Function.iterate_zero_apply,Function.iterate_one,h,load_width] <;> omega

theorem cycle_spec (x : State) :
    Trip (cycle P) width (load x) (load (tick P x)) 5253
      (max (size x) (size (tick P x))+56) := by
  rcases x with ⟨j,S⟩
  cases j with
  | start | enter | visit | done => exact single P _ rfl
  | flow c b t =>
    rcases t with ⟨A,L,e,h⟩
    cases b with
    | true => exact single P _ rfl
    | false =>
      cases L with
      | nil => exact single P _ rfl
      | cons r L =>
        obtain ⟨he,hp⟩ := read_spec P c A r L e h S
        refine ⟨5253,le_rfl,he,?_⟩
        intro i hi
        rcases Nat.eq_or_lt_of_le hi with rfl | hi
        · rw [he,load_width]; omega
        · obtain ⟨t,_,eq,ht⟩ := hp i (by omega)
          rw [eq,width_eq]
          dsimp only
          omega

theorem execute (L : List Row) :
    let r := P.execute L
    ∃ k ≤ 5253*(2*r.spent),
      (∀ i ≥ k, (cycle P)^[i] (load (beginAt L)) = load (halt r)) ∧
      (∀ i, ((cycle P)^[i] (load (beginAt L))).words.length ≤ 32*r.space+56) := by
  have hs : ∀ s, width (load s) ≤ size s + 56 := by intro s; rw [load_width]; omega
  have h := Trip.refine (execute_spec P L) (cycle P) width load 5253 56 hs (cycle_spec P)
  exact h.extend rfl

end CPU
end
end Lumii.PlaneCut.Control
