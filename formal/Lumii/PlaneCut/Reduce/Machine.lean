import Lumii.PlaneCut.Reduce.Volume

/-!
Evaluate compression depth first. The list of requests is only a proof
index. A merge holds the input, two halves and waiting results while its
children run in sequence. Tail-recursive shortening passes only the
new summary and two counters to the next step.
Within one request we conservatively reserve one slot per charged step.
-/

namespace Lumii.PlaneCut.Reduce
noncomputable section
open scoped Classical

structure Packet (K : Type) where
  out : List K
  spent : ℕ
  space : ℕ

structure Machine {K : Type} (C : Catalogue K) where
  half : List K → List K × ℕ
  finish : List K → List (List K) × ℕ
  coeff : ℕ
  deg : ℕ
  same : ∀ L, (half L).1 = C.halver.half L
  masks : ∀ L, ((finish L).1.map fun r => (↑r.toFinset : Set K)).toFinset = C.masks L
  bound : ∀ L, max (half L).2 (finish L).2 ≤
    coeff * ((1+(C.masks L).card) * (1+L.length)^deg)

namespace Machine
variable {K : Type} {C : Catalogue K} (M : Machine C)

def rate (L : List K) := M.coeff * ((1+(C.masks L).card) * (1+L.length)^M.deg)

def merge (b : ℕ) : ℕ → List K → Packet K
  | 0, L => ⟨L,1,1⟩
  | h+1, L =>
    if h < b then ⟨L,1,1⟩ else
      let a := merge b h (L.take (2^h))
      let d := merge b h (L.drop (2^h))
      let r := M.half (a.out ++ d.out)
      let scan := 3*(L.length+1)
      ⟨r.1,scan + a.spent + d.spent + r.2,scan + max (max a.space d.space) r.2⟩

def trim (a : ℕ) : ℕ → List K → Packet K
  | 0, L => ⟨L,1,1⟩
  | h+1, L =>
    if h < a then ⟨L,1,1⟩ else
      let t := M.half L
      let r := trim a h t.1
      ⟨r.out,t.2+r.spent,max t.2 r.space⟩

/-- Carry the two running charges forward, so there is no need to
retain a stack of summaries when shortening the root. -/
def shorten (a : ℕ) : ℕ → List K → ℕ → ℕ → Packet K
  | 0, L, cost, peak => ⟨L,cost+1,max peak 1⟩
  | h+1, L, cost, peak =>
    if h < a then ⟨L,cost+1,max peak 1⟩ else
      let t := M.half L
      shorten a h t.1 (cost+t.2) (max peak t.2)

theorem shorten_eq (a h : ℕ) (L : List K) (cost peak : ℕ) :
    M.shorten a h L cost peak =
      ⟨(M.trim a h L).out,cost+(M.trim a h L).spent,max peak (M.trim a h L).space⟩ := by
  induction h generalizing L cost peak with
  | zero => rfl
  | succ h ih =>
    simp only [shorten,trim]
    split
    · rfl
    · rw [ih,add_assoc,max_assoc]

theorem shorten_zero (a h : ℕ) (L : List K) :
    M.shorten a h L 0 0 = M.trim a h L := by
  simp [shorten_eq]

theorem merge_spec (b h : ℕ) (L : List K) (hl : L.length = 2^h) (R : ℕ)
    (hr : ∀ X ∈ C.halver.mergeInputs b h L, M.rate X ≤ R) :
    let p := M.merge b h L
    p.out = C.halver.merge b h L ∧
      p.spent ≤ 6*(h+1)*L.length + ((C.halver.mergeInputs b h L).map M.rate).sum ∧
      p.space ≤ 12*L.length + R := by
  induction h generalizing L with
  | zero => simp [merge, Halver.merge, Halver.mergeInputs,hl]; omega
  | succ h ih =>
    have pos : 0 < 2^h := by positivity
    rw [pow_succ] at hl
    by_cases hn : h < b
    · simp only [merge,Halver.merge,Halver.mergeInputs,ite_eq_left hn,List.map_nil,
        List.sum_nil,add_zero,hl]
      exact ⟨trivial,by nlinarith,by omega⟩
    let A := L.take (2^h)
    let D := L.drop (2^h)
    let X := C.halver.merge b h A ++ C.halver.merge b h D
    have ha : A.length = 2^h := by simp [A,hl]
    have hd : D.length = 2^h := by simp [D,hl]; omega
    simp only [Halver.mergeInputs,ite_eq_right hn,List.mem_append,List.mem_singleton] at hr
    obtain ⟨ea,ta,pa⟩ := ih A ha (fun _ hx => hr _ (Or.inl (Or.inl hx)))
    obtain ⟨ed,td,pd⟩ := ih D hd (fun _ hx => hr _ (Or.inl (Or.inr hx)))
    have hs : (M.half X).2 ≤ M.rate X := (le_max_left _ _).trans (M.bound X)
    have hs' := hs.trans (hr X (Or.inr rfl))
    rw [ha] at ta pa
    rw [hd] at td pd
    simp only [merge,Halver.merge,Halver.mergeInputs,ite_eq_right hn,List.map_append,
      List.sum_append,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,add_zero]
    change (M.half ((M.merge b h A).out ++ (M.merge b h D).out)).1 = _ ∧ _
    simp only [show L.take (2^h) = A from rfl,show L.drop (2^h) = D from rfl,ea,ed]
    refine ⟨M.same X,?_,?_⟩
    · rw [hl]
      change 3*(2^h*2+1) + (M.merge b h A).spent + (M.merge b h D).spent + (M.half X).2 ≤ _
      unfold X at hs
      nlinarith
    · rw [hl]
      change 3*(2^h*2+1) + max (max (M.merge b h A).space (M.merge b h D).space)
        (M.half X).2 ≤ _
      omega

theorem trim_spec (a h : ℕ) (L : List K) (R : ℕ)
    (hr : ∀ X ∈ C.halver.trimInputs a h L, M.rate X ≤ R) :
    let p := M.trim a h L
    p.out = C.halver.trim a h L ∧
      p.spent ≤ 1 + ((C.halver.trimInputs a h L).map M.rate).sum ∧
      p.space ≤ 1 + R := by
  induction h generalizing L with
  | zero => simp [trim,Halver.trim,Halver.trimInputs]
  | succ h ih =>
    by_cases hn : h < a
    · simp [trim,Halver.trim,Halver.trimInputs,hn]
    simp only [Halver.trimInputs,ite_eq_right hn,List.mem_cons] at hr
    obtain ⟨eq,t,p⟩ := ih (C.halver.half L) (fun _ hx => hr _ (Or.inr hx))
    have hs : (M.half L).2 ≤ M.rate L := (le_max_left _ _).trans (M.bound L)
    have hs' := hs.trans (hr _ (Or.inl rfl))
    simp only [trim,Halver.trim,Halver.trimInputs,ite_eq_right hn,M.same,
      List.map_cons,List.sum_cons]
    exact ⟨eq,by omega,by omega⟩

variable [Listing K]

structure Summary (K : Type) where
  kept : List K
  rows : List (List K)
  spent : ℕ
  space : ℕ

def runPadded (ρ H : ℕ) (L : List K) : Summary K :=
  let b := C.mergeExp ρ H
  let s := M.merge b H L
  let r := M.shorten (C.rootExp ρ) (min H b) s.out 0 0
  let u := M.finish r.out
  ⟨r.out,u.1,2*L.length+s.spent+r.spent+u.2,2*L.length + max (max s.space r.space) u.2⟩

/-- The padding key sort is charged separately by `Sort.jobs`. -/
def run (ρ : ℕ) (F : Finset K) : Summary K :=
  M.runPadded ρ (Nat.clog 2 F.card) (pad F)

def largest (ρ : ℕ) (F : Finset K) :=
  (insert 0 (((C.requests ρ F).map M.rate).toFinset)).max' (by simp)

theorem run_spec (ρ : ℕ) (F : Finset K) (hf : F.Nonempty) :
    let p := M.run ρ F
    p.kept = C.compress ρ F ∧
    (p.rows.map fun r => (↑r.toFinset : Set K)).toFinset = C.masks (C.compress ρ F) ∧
    p.spent ≤ 10*(Nat.clog 2 F.card+1)*(pad F).length +
      ((C.requests ρ F).map M.rate).sum ∧
    p.space ≤ 14*(pad F).length + M.largest ρ F := by
  let H := Nat.clog 2 F.card
  let b := C.mergeExp ρ H
  let A := C.halver.merge b H (pad F)
  have hr : ∀ L ∈ C.requests ρ F, M.rate L ≤ M.largest ρ F := by
    intro L hl
    exact Finset.le_max' _ _ (Finset.mem_insert_of_mem (List.mem_toFinset.mpr
      (List.mem_map_of_mem hl)))
  simp only [Catalogue.requests,List.mem_append,List.mem_singleton] at hr
  obtain ⟨es,ts,ps⟩ := M.merge_spec b H (pad F) (pad_spec F hf).1 (M.largest ρ F)
    (fun _ hx => hr _ (Or.inl (Or.inl hx)))
  obtain ⟨er,tr,pr⟩ := M.trim_spec (C.rootExp ρ) (min H b) A (M.largest ρ F)
    (fun _ hx => hr _ (Or.inl (Or.inr hx)))
  have hu : (M.finish (C.compress ρ F)).2 ≤ M.rate (C.compress ρ F) :=
    (le_max_right _ _).trans (M.bound _)
  have hu' := hu.trans (hr _ (Or.inr rfl))
  have hp : 0 < (pad F).length := by rw [(pad_spec F hf).1]; positivity
  have et : (M.trim (C.rootExp ρ) (min H b) A).out = C.compress ρ F := er
  unfold run runPadded
  dsimp only
  rw [M.shorten_zero,es]
  unfold A at et tr pr
  rw [et]
  refine ⟨rfl,M.masks _,?_,?_⟩
  · simp only [Catalogue.requests,List.map_append,List.sum_append,List.map_cons,List.sum_cons,
      List.map_nil,List.sum_nil,add_zero]
    unfold b H at ts tr
    nlinarith
  · unfold b H at ps pr ⊢
    omega

end Machine
end
end Lumii.PlaneCut.Reduce
