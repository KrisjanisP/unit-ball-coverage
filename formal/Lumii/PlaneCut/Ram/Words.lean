import Lumii.PlaneCut.Ram.Conflict

/-! Fixed-width real word encodings for saved geometry. -/

open Lumii.SphereChart

namespace Lumii.PlaneCut.Ram
noncomputable section

def cellWords (c : Direct.Cell) : Fin 10 → ℝ :=
  ![c.lo,c.hi,Conflict.sign c.bottom,Conflict.centre c.bottom 0,
    Conflict.centre c.bottom 1,Conflict.rad c.bottom,Conflict.sign c.top,
    Conflict.centre c.top 0,Conflict.centre c.top 1,Conflict.rad c.top]

private theorem key_eq_of_words {k k' : Key}
    (hx : k.1 0 = k'.1 0) (hy : k.1 1 = k'.1 1) (hr : k.2 = k'.2) : k = k' :=
  Prod.ext ((Direct.plane_eq_iff _ _).mpr ⟨hx,hy⟩) hr

private theorem side_eq_of_words {s t : Side}
    (htag : Conflict.sign s = Conflict.sign t)
    (hx : Conflict.centre s 0 = Conflict.centre t 0)
    (hy : Conflict.centre s 1 = Conflict.centre t 1)
    (hr : Conflict.rad s = Conflict.rad t) : s = t := by
  cases s with
  | flat y =>
    cases t with
    | flat z => exact congrArg Side.flat hy
    | arc k u => cases u <;> norm_num [Conflict.sign] at htag
  | arc k u =>
    cases t with
    | flat y => cases u <;> norm_num [Conflict.sign] at htag
    | arc k' u' =>
      have hu : u = u' := by
        cases u <;> cases u' <;> norm_num [Conflict.sign] at htag <;> rfl
      have hk : k = k' := key_eq_of_words hx hy hr
      rw [hk,hu]

theorem cellWords_injective : Function.Injective cellWords := by
  intro a b h
  have hlo : a.lo = b.lo := congrFun h 0
  have hhi : a.hi = b.hi := congrFun h 1
  have hbottom : a.bottom = b.bottom :=
    side_eq_of_words (congrFun h 2) (congrFun h 3) (congrFun h 4) (congrFun h 5)
  have htop : a.top = b.top :=
    side_eq_of_words (congrFun h 6) (congrFun h 7) (congrFun h 8) (congrFun h 9)
  cases a
  cases b
  dsimp only at hlo hhi hbottom htop
  cases hlo
  cases hhi
  cases hbottom
  cases htop
  rfl

/-- The first word distinguishes vertices, walls, lower arcs, and upper arcs. -/
def cutWords : Direct.Cut → Fin 6 → ℝ
  | .vertex p => ![0,p 0,p 1,0,0,0]
  | .edge (.wall x lo hi _) => ![1,x,0,0,lo,hi]
  | .edge (.arc k u lo hi _ _) => ![if u then 3 else 2,k.1 0,k.1 1,k.2,lo,hi]

theorem cutWords_injective : Function.Injective cutWords := by
  intro a b h
  have htag := congrFun h (0 : Fin 6)
  have hx := congrFun h (1 : Fin 6)
  have hy := congrFun h (2 : Fin 6)
  have hr := congrFun h (3 : Fin 6)
  have hlo := congrFun h (4 : Fin 6)
  have hhi := congrFun h (5 : Fin 6)
  cases a with
  | vertex p =>
    cases b with
    | vertex q => exact congrArg Direct.Cut.vertex ((Direct.plane_eq_iff p q).mpr ⟨hx,hy⟩)
    | edge b =>
      cases b with
      | wall => norm_num [cutWords] at htag
      | arc _ u => cases u <;> norm_num [cutWords] at htag
  | edge a =>
    cases b with
    | vertex q =>
      cases a with
      | wall => norm_num [cutWords] at htag
      | arc _ u => cases u <;> norm_num [cutWords] at htag
    | edge b =>
      cases a with
      | wall x lo hi hlt =>
        cases b with
        | wall x' lo' hi' hlt' =>
          change x = x' at hx
          change lo = lo' at hlo
          change hi = hi' at hhi
          cases hx
          cases hlo
          cases hhi
          rfl
        | arc _ u => cases u <;> norm_num [cutWords] at htag
      | arc k u lo hi hlt hd =>
        cases b with
        | wall => cases u <;> norm_num [cutWords] at htag
        | arc k' u' lo' hi' hlt' hd' =>
          have hu : u = u' := by
            cases u <;> cases u' <;> norm_num [cutWords] at htag <;> rfl
          have hk : k = k' := key_eq_of_words hx hy hr
          change lo = lo' at hlo
          change hi = hi' at hhi
          cases hu
          cases hk
          cases hlo
          cases hhi
          rfl

def flatten {α : Type} {n : ℕ} (f : α → Fin n → ℝ) (L : List α) : List ℝ :=
  L.flatMap (fun x => List.ofFn (f x))

theorem flatten_length {α : Type} {n : ℕ} (f : α → Fin n → ℝ) (L : List α) :
    (flatten f L).length = n * L.length := by
  induction L with
  | nil => simp [flatten]
  | cons x L ih =>
    simp only [flatten,List.flatMap_cons,List.length_append,List.length_ofFn,
      List.length_cons,Nat.mul_succ]
    rw [← flatten,ih,Nat.add_comm]

theorem flatten_injective {α : Type} {n : ℕ} (f : α → Fin n → ℝ)
    (hf : Function.Injective f) (hn : 0 < n) : Function.Injective (flatten f) := by
  intro L M h
  have hlen : L.length = M.length := Nat.eq_of_mul_eq_mul_left hn (by
    simpa only [flatten_length] using congrArg List.length h)
  induction L generalizing M with
  | nil =>
    cases M with
    | nil => rfl
    | cons => simp at hlen
  | cons x L ih =>
    cases M with
    | nil => simp at hlen
    | cons y M =>
      change List.ofFn (f x) ++ flatten f L = List.ofFn (f y) ++ flatten f M at h
      obtain ⟨hp,ht⟩ := List.append_inj h (by simp only [List.length_ofFn])
      rw [hf (List.ofFn_injective hp),ih ht (Nat.succ.inj hlen)]

end
end Lumii.PlaneCut.Ram
