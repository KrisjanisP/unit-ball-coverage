import Lumii.Driver.Port

/-! A sequence of ticks, checking the request before each data access. -/

open Lumii.PlaneCut.Ram.Scan

namespace Lumii.Driver.Addressed.Port
noncomputable section

variable {b : ℕ} {M : Machine} {x y z : Port b} {i j : ℕ}

def Span (M : Machine) (x y : Port b) (i : ℕ) : Prop :=
  (tick M)^[i] x = y ∧ ∀ l < i, Safe M ((tick M)^[l] x)

theorem Span.refl (M : Machine) (x : Port b) : Span M x x 0 :=
  ⟨rfl,by simp⟩

theorem Span.single (h : Safe M x) (he : tick M x = y) : Span M x y 1 :=
  ⟨he,by intro l hl; rw [show l = 0 by omega]; exact h⟩

theorem Span.join (h : Span M x y i) (g : Span M y z j) : Span M x z (i+j) := by
  constructor
  · rw [Nat.add_comm,Function.iterate_add_apply,h.1,g.1]
  · intro l hl
    by_cases hli : l < i
    · exact h.2 l hli
    · rw [show l = l-i+i by omega,Function.iterate_add_apply,h.1]
      exact g.2 _ (by omega)

/-- Reading a prefix leaves everything except the operand buffer unchanged. -/
theorem read_prefix (x : State) (op : Ins) (hp : M.rom[x.pc]? = some op)
    (hx : x.Fits b) (n : ℕ) (hn : n ≤ count op (x.bank.top (src op))) :
    Span M (image b x []) (image b x ((x.bank.addresses (src op) n).map x.bank.mem)) n := by
  induction n with
  | zero => exact Span.refl _ _
  | succ n ih =>
    have h := ih (by omega)
    let a := src op
    let vs := (x.bank.addresses a n).map x.bank.mem
    let i := cell a (x.bank.top a - 1 - n)
    have hc := count_le op (x.bank.top a)
    have hl : vs.length = n := by simp [vs,Bank.addresses]
    have htop := hx a
    have hn' : n < count op (x.bank.top a) := hn
    have hi : i < 4*b := cell_lt a (by omega)
    have hr : request M (image b x vs).ctl = .read i := by
      simp only [request,image,hp,issue,hl]
      rw [ite_eq_left hn']
    have ht : tick M (image b x vs) = image b x (vs ++ [x.bank.mem i]) := by
      rw [tick,hr,respond,dite_eq_left hi]
      rfl
    have hs : Safe M (image b x vs) :=
      ⟨hl.trans_le (hn'.le.trans hc.2),hx,by rw [hr]; exact hi⟩
    have hv : (x.bank.addresses (src op) (n+1)).map x.bank.mem = vs ++ [x.bank.mem i] := by
      simp only [Bank.addresses,List.range_succ,List.map_append,List.map_singleton,vs,i,a]
    rw [hv]
    exact h.join (Span.single hs ht)

private theorem restrict_write (m : ℕ → ℝ) (i : ℕ) (v : ℝ) (hi : i < 4*b) :
    Function.update (fun j : Fin (4*b) => m j.val) ⟨i,hi⟩ v =
      fun j => Function.update m i v j.val := by
  funext j
  by_cases he : j.val = i
  · subst i
    simp
  · simp [Function.update_of_ne he, Function.update_of_ne
      (show j ≠ ⟨i,hi⟩ from fun h => he (congrArg Fin.val h))]

private theorem write_image (x : State) (vs : List ℝ) (y : State) (out : Option (ℕ × ℝ))
    (hm : y.bank.mem = match out with
      | none => x.bank.mem
      | some (i,v) => Function.update x.bank.mem i v)
    (hw : ∀ i w, out = some (i,w) → i < 4*b) :
    let c := (image b y []).ctl
    (Request.commit c out).Valid b ∧
      (image b x vs).respond (.commit c out) = image b y [] := by
  rcases out with _ | ⟨i,v⟩
  · exact ⟨trivial,by simp only [respond,image,hm]⟩
  · have hi := hw i v rfl
    exact ⟨hi,by simp only [respond,dite_eq_left hi,image,hm,restrict_write _ i v hi]⟩

theorem commit (x : State) (op : Ins) (hp : M.rom[x.pc]? = some op)
    (hx : x.Fits b) (hs : (act op x).Safe b) :
    let u := act op x
    Span M (image b x (u.reads.map x.bank.mem)) (image b u.next []) 1 := by
  let u := act op x
  let vs := u.reads.map x.bank.mem
  have hl : vs.length = count op (x.bank.top (src op)) := by
    simp [vs,u,act,Bank.addresses]
  have hr : request M (image b x vs).ctl = .commit (image b u.next []).ctl u.store := by
    simp only [request,image,hp,issue,hl,lt_self_iff_false,ite_false]
    have hvs : vs = ((x.bank.addresses (src op) (count op (x.bank.top (src op)))).map x.bank.mem) :=
      rfl
    simp only [u,act,← hvs]
    cases he : (evaluate op x.pc x.reg vs).out with
    | none => rfl
    | some p => cases p; rfl
  have hw := write_image x vs u.next u.store rfl hs.2.2
  have safe : Safe M (image b x vs) := by
    refine ⟨?_,hx,?_⟩
    · simpa only [image,vs,List.length_map,u] using hs.1
    · rw [hr]; exact hw.1
  exact Span.single safe (by rw [tick,hr]; exact hw.2)

theorem one_instruction (M : Machine) (x : State) (hx : x.Fits b)
    (hs : (execute M x).Safe b) :
    ∃ n ≤ 5, Span M (image b x []) (image b (step M x) []) n := by
  cases hp : M.rom[x.pc]? with
  | none =>
    simp only [step,execute,hp]
    exact ⟨0,Nat.zero_le _,Span.refl _ _⟩
  | some op =>
    simp only [step,execute,hp] at hs ⊢
    have h := read_prefix x op hp hx _ le_rfl
    exact ⟨_,Nat.succ_le_succ (count_le op _).2,h.join (commit x op hp hx hs)⟩

end
end Lumii.Driver.Addressed.Port
