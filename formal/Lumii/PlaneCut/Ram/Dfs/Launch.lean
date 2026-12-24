import Lumii.PlaneCut.Ram.Dfs.ABI
import Lumii.PlaneCut.Ram.Bounds.Box
import Lumii.PlaneCut.Ram.Scale

/-!
Group, enclose, count and select the stopping exponent. On a nonempty
input, place the square's ten words in the cell registers and the initial
reference answer on the operand stack. Empty input returns three zeros.
-/

namespace Lumii.PlaneCut.Ram.Dfs
noncomputable section
open Input Device Control Scan Direct

def firstCode (l : Labels) : List Ins :=
  [.scalar (.load 7),.scalar (.load 6),.scalar (.load 6),
   .scalar (.load 10),.save 14,.scalar (.load 8),.save 10,.scalar (.load 5),.save 11,
   .scalar .zero,.save 12,.scalar .zero,.save 13,
   .scalar .zero,.scalar (.load 6),.scalar .sub,.save 0,.scalar (.load 6),.save 1,
   .scalar .zero,.save 2,.scalar .zero,.save 3,.scalar (.load 0),.save 4,
   .scalar .zero,.save 5,.scalar (.load 6),.save 8,.scalar .zero,.save 6,
   .scalar .zero,.save 7,.scalar .zero,.save 9,.jump l.call]

def emptyCode (l : Labels) : List Ins := [.scalar .zero,.scalar .zero,.scalar .zero,.jump l.ret]

def guardCode (a : ℕ) : List Ins := [.scalar (.load 5),.scalar .zero,.branch (a+39)]

def launch (l : Labels) (a : ℕ) := guardCode a ++ (firstCode l ++ emptyCode l)

def startup (l : Labels) (ρ : ℕ) : List Ins :=
  Group.code 0 ++ (Bounds.code 87 ++ (Scale.code 155 ρ ++ launch l (155+(19+2*ρ))))

theorem startup_length (l : Labels) (ρ : ℕ) : (startup l ρ).length = 217+2*ρ := by
  simp only [startup,List.length_append,Group.code_length,Bounds.code_length,Scale.code_length]
  rw [show (launch l (155+(19+2*ρ))).length = 43 from rfl]; omega

def first (p ρ : ℕ) (D : Block) :=
  entry p ρ (Nat.log ρ D.data.length) D (Cell.save (Trapezoid.square D.bound)) D.data.length
    0 (point D.bound D.bound,(D.data.map Row.outside).sum) []

private theorem square_regs (x : ℝ) (hx : 0 < x) (ρ n k : ℕ) :
    arg (Cell.save (Trapezoid.square x)) ρ n k 0 =
      ![-x,x,0,0,-x,0,0,0,x,0,(n:ℝ),(k:ℝ),0,0,(ρ:ℝ)] := by
  simp only [Trapezoid.square,hx,↓reduceIte]
  funext j; fin_cases j <;> rfl

variable {M : Machine} {l : Labels} {a : ℕ}

private theorem first_eq (h : M.Fits (a+3) (firstCode l)) (ρ : ℕ) (D : Block)
    (v : Fin 15 → ℝ) (hk : v 5 = (D.data.length:ℝ)) (hb : v 6 = D.bound)
    (he : v 7 = (D.data.map Row.outside).sum) (hn : v 8 = (Nat.log ρ D.data.length:ℝ))
    (hr : v 10 = (ρ:ℝ)) :
    M.step^[36] (mem (a+3) v [] (flatten rowWords D.data) [] []) = first l.call ρ D := by
  have hx : 0 < D.bound := by
    have eq : 1+Bounds.extentMax D.data = D.bound := by
      simp only [Bounds.extentMax,Boot.radius_eq,Block.bound]
    rw [← eq]; exact add_pos_of_pos_of_nonneg zero_lt_one (Bounds.extent_nonneg _)
  refine h.line rfl ?_
  simp only [firstCode,Line,load,save,zero,sub,jump,pc,or_true,true_or,true_and,eq_self,
    first,entry,square_regs D.bound hx]
  congr 1
  · funext j
    fin_cases j <;> simp [Function.update,hk,hb,hn,hr]
  · rw [he,hb]; rfl

private theorem choose (h : M.Fits a (launch l a)) (ρ : ℕ) (D : Block)
    (v : Fin 15 → ℝ) (hk : v 5 = (D.data.length:ℝ)) (hb : v 6 = D.bound)
    (he : v 7 = (D.data.map Row.outside).sum) (hn : v 8 = (Nat.log ρ D.data.length:ℝ))
    (hr : v 10 = (ρ:ℝ)) :
    Trip M.step Store.width (mem a v [] (flatten rowWords D.data) [] [])
      (if D.data.length = 0 then back l.ret v (0,0) [] else first l.call ρ D)
      39 (59+5*D.data.length) := by
  unfold launch at h
  let L := flatten rowWords D.data
  have g : M.step^[3] (mem a v [] L [] []) =
      mem (if v 5 ≤ 0 then a+39 else a+3) v [] L [] [] := by
    refine h.left.line rfl ?_
    simp only [guardCode,Line,load,zero,branch,pc,or_true,true_or,true_and,eq_self]
  rw [hk] at g
  by_cases hem : D.data.length = 0
  · rw [ite_eq_left hem]
    rw [ite_eq_left (by simp [hem])] at g
    have hl : L = [] := by simp [L,List.length_eq_zero_iff.mp hem,flatten]
    have hout : M.step^[4] (mem (a+39) v [] L [] []) = back l.ret v (0,0) [] := by
      rw [hl]
      refine h.right.right.line rfl ?_
      simp only [emptyCode,Line,zero,jump,pc,or_true,true_or,true_and,eq_self]
      rfl
    apply ((M.trip_of_eq g).join (M.trip_of_eq hout)).mono (by decide)
    simp only [mem_width,hl,List.length_nil]; omega
  · rw [ite_eq_right hem]
    rw [ite_eq_right (not_le.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hem)))] at g
    have hout := first_eq (a := a) h.right.left ρ D v hk hb he hn hr
    apply ((M.trip_of_eq g).join (M.trip_of_eq hout)).mono le_rfl
    simp only [mem_width,L,flatten_length,List.length_nil]; omega

/-- The first address after the insertion grouper. A different prefix
may jump here with distinct rows and arbitrary scratch registers. -/
def grouped (D : Block) (u : Fin 15 → ℝ) :=
  mem 87 u [] (flatten rowWords D.data) [] []

theorem grouped_trip {ρ : ℕ} (h : M.Fits 0 (startup l ρ)) (hρ : 1 < ρ)
    (D : Block) (u : Fin 15 → ℝ) :
    ∃ v, Trip M.step Store.width (grouped D u)
      (if D.data.length = 0 then back l.ret v (0,0) [] else first l.call ρ D)
      (82*D.data.length+70+2*ρ) (75+5*D.data.length) := by
  let k := D.data.length
  unfold startup at h
  have hc := h.right
  rw [Group.code_length] at hc
  have hd := hc.right
  rw [Bounds.code_length] at hd
  have hf := hd.right
  rw [Scale.code_length] at hf
  obtain ⟨w,hb⟩ := Bounds.bounds_trip (a := 87) hc.left u D
  let z := Bounds.fields w k D.bound (D.data.map Row.outside).sum
  obtain ⟨v,hv,hn,hr,hs⟩ := Scale.scale_trip (a := 155) hd.left hρ k z rfl
    (flatten rowWords D.data)
  have hl := choose (a := 155+(19+2*ρ)) hf ρ D v (hv 5 (by decide)) (hv 6 (by decide))
    (hv 7 (by decide)) hn hr
  refine ⟨v,((hb.join hs).join hl).mono ?_ ?_⟩
  · unfold k; omega
  · rw [flatten_length]; omega

theorem startup_trip {ρ : ℕ} (h : M.Fits 0 (startup l ρ)) (hρ : 1 < ρ) (L : List Row) :
    let D := Block.ofList L
    ∃ v, Trip M.step Store.width (Store.start L)
      (if D.data.length = 0 then back l.ret v (0,0) [] else first l.call ρ D)
      (119*L.length+61*(group L).2+72+2*ρ) (75+5*L.length) := by
  have hstart : (Store.start L : Mem) =
      mem 0 (fun _ => 0) [] (flatten rowWords L) [] [] := by
    unfold Store.start mem
    congr 1
    funext j; fin_cases j <;> rfl
  have hlen : (Block.ofList L).data.length ≤ L.length := group_length_le L
  have hfront := h
  unfold startup at hfront
  obtain ⟨u,hg⟩ := Group.group_trip hfront.left (fun _ => 0) L
  rw [← hstart] at hg
  obtain ⟨v,hv⟩ := grouped_trip h hρ (Block.ofList L) u
  exact ⟨v,(hg.join hv).mono (by omega) (by omega)⟩

end
end Lumii.PlaneCut.Ram.Dfs
