import Lumii.Driver.PrimitiveCode
import Lumii.Driver.PrimitiveStore
import Lumii.Driver.PortImage

/-!
Compile each ROM entry at its original index. Each addressed step takes
at most 23 primitive ticks, including the jump to the next block.
The next block accepts whatever scratch values the previous one left.
-/

open Lumii.PlaneCut.Ram.Scan Lumii.PlaneCut.Ram.Rewrite

namespace Lumii.Driver.Addressed.Primitive
noncomputable section

def compile (M : Machine) : Program := M.rom.mapIdx emit

theorem compile_length (M : Machine) : (compile M).length = M.rom.length :=
  List.length_mapIdx

theorem compile_getElem? (M : Machine) (i : ℕ) :
    (compile M)[i]? = Option.map (emit i) M.rom[i]? :=
  List.getElem?_mapIdx

theorem compile_height (M : Machine) (c : Block) (hc : c ∈ compile M) : c.height ≤ 23 := by
  obtain ⟨i,hi,rfl⟩ := List.mem_mapIdx.mp hc
  exact emit_height i M.rom[i]

variable {b : ℕ}

def Store.port (x : Store b) (pc : ℕ) : Port b := ⟨⟨pc,x.reg,x.top,[]⟩,x.mem⟩

def Store.Represents (x : Store b) (y : Mem) : Prop := (x.port y.pc).Represents y

theorem cut_extend (x : Store b) (pc : ℕ) :
    cut b (input (x.port pc).extend x.tmp x.addr) = x :=
  congrArg (fun z : Port b => {x with mem := z.mem}) (Port.image_extend (x.port pc) rfl)

theorem cut_represents {x : State} {y : Mem} (hx : x.Fits b) (hy : x.decode = view y)
    (tmp : Fin 4 → ℝ) (addr : ℕ) : (cut b (input x tmp addr)).Represents y := by
  have hp : x.pc = y.pc := congrArg Logical.pc hy
  unfold Store.Represents
  rw [← hp]
  exact Port.image_represents hx hy

theorem load_mem_unused (y : Mem) (unused : ℕ → ℝ) (tmp : Fin 4 → ℝ) (addr : ℕ)
    (i : Fin (4*b)) (hi : ∀ a j, cell a j = i.val → (load y unused).bank.top a ≤ j) :
    (cut b (input (load y unused) tmp addr)).mem i = unused i.val :=
  Port.load_image_mem_unused y unused i hi

theorem one_instruction (M : Machine) (x : State) (tmp : Fin 4 → ℝ) (addr : ℕ)
    (hx : x.Fits b) (hy : (step M x).Fits b) :
    ∃ k ≤ 23, ∃ tmp' addr', Span (compile M)
      (entry (compile M) x.pc (cut b (input x tmp addr)))
      (entry (compile M) (step M x).pc (cut b (input (step M x) tmp' addr'))) k := by
  cases he : M.rom[x.pc]? with
  | none =>
    simp only [step,execute,he]
    exact ⟨0,Nat.zero_le _,tmp,addr,Span.refl _ _⟩
  | some op =>
    simp only [step,execute,he] at hy ⊢
    obtain ⟨safe,tmp',addr',ev⟩ := emit_correct op x tmp addr hx hy
    obtain ⟨k,hk,hs⟩ := block_span (compile M) _ _ safe
    rw [ev] at hs
    refine ⟨k,hk.trans (emit_height _ _),tmp',addr',?_⟩
    simpa only [entry,compile_getElem?,he,Option.map_some] using hs

theorem span_prefix {M : Machine} (x : State) (tmp : Fin 4 → ℝ) (addr : ℕ)
    (h : ∀ i, ((step M)^[i] x).Fits b) (j : ℕ) :
    ∃ n ≤ 23*j, ∃ tmp' addr', Span (compile M)
      (entry (compile M) x.pc (cut b (input x tmp addr)))
      (entry (compile M) ((step M)^[j] x).pc (cut b (input ((step M)^[j] x) tmp' addr'))) n := by
  induction j with
  | zero => exact ⟨0,Nat.zero_le _,tmp,addr,Span.refl _ _⟩
  | succ j ih =>
    obtain ⟨n,hn,t,d,hs⟩ := ih
    have hy := h (j+1)
    rw [Function.iterate_succ_apply'] at hy ⊢
    obtain ⟨k,hk,t',d',hl⟩ := one_instruction M _ t d (h j) hy
    exact ⟨n+k,by omega,t',d',hs.join hl⟩

def Runs (p : Program) (u v : Stacks) (t b : ℕ) : Prop :=
  let init := u.store 0 (fun _ => 0)
  (∀ unused tmp addr, (cut b (input (load init unused) tmp addr)).Represents init) ∧
  ∀ x : Store b, x.Represents init →
    let a := entry p 0 x
    (∃ j ≤ t, ∃ w, ((tick p)^[j] a).pc = none ∧
      ((tick p)^[j] a).file.Represents (v.store p.length w) ∧
      ∀ i ≥ j, (tick p)^[i] a = (tick p)^[j] a) ∧
    ∀ i, Safe ((tick p)^[i] a)

/-- Every initial packing works, with no restriction on the scratch
registers or unused cells. After exit the entire configuration is fixed. -/
theorem compiled {M : Machine} {u v : Stacks} {t b : ℕ} (h : RunsOn M u v t b) :
    Runs (compile M) u v (23*t) b := by
  refine ⟨fun unused _ _ => Port.load_represents _ (h.2 0) unused,?_⟩
  intro x hx
  obtain ⟨⟨j,hj,w,hd,_⟩,ha⟩ := simulate h (x.port 0).extend hx.2.2
  obtain ⟨n,hn,tmp,addr,hs⟩ := span_prefix (x.port 0).extend x.tmp x.addr
    (M := M) (fun i => (ha i).1) j
  rw [cut_extend] at hs
  let a := entry (compile M) 0 x
  let y := (step M)^[j] (x.port 0).extend
  change Span (compile M) a (entry (compile M) y.pc (cut b (input y tmp addr))) n at hs
  have hp : y.pc = M.rom.length := congrArg Logical.pc hd
  have e : ((tick (compile M))^[n] a).pc = none := by
    rw [hs.1]
    simp only [entry,hp,compile_getElem?,List.getElem?_eq_none le_rfl,Option.map_none]
  have ho : ((tick (compile M))^[n] a).file.Represents (v.store (compile M).length w) := by
    rw [hs.1,compile_length]
    exact cut_represents (ha j).1 hd tmp addr
  have safe : Safe ((tick (compile M))^[n] a) := by
    unfold Safe
    rw [e]
    exact ⟨ho.2.1,trivial⟩
  have fixed : tick (compile M) ((tick (compile M))^[n] a) = (tick (compile M))^[n] a := by
    rw [tick,e]
  have hstop (i : ℕ) (hi : n ≤ i) : (tick (compile M))^[i] a = (tick (compile M))^[n] a := by
    rw [show i = i-n+n by omega,Function.iterate_add_apply]
    exact Function.iterate_fixed fixed _
  refine ⟨⟨n,by omega,w,e,ho,hstop⟩,fun i => ?_⟩
  rcases lt_or_ge i n with hi | hi
  · exact hs.2 i hi
  · rw [hstop i hi]
    exact safe

end
end Lumii.Driver.Addressed.Primitive
