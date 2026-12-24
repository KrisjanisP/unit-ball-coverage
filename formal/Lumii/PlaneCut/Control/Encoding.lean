import Lumii.PlaneCut.Control.State
import Lumii.PlaneCut.Ram.Words

/-!
Lossless encoding of the live controller state. A length precedes each
variable-size list. The code counts the fields of the job and return
stack, not the scratch space of a local task. A carry saves just a tag
and a length, and does not save another copy of the active rows.
-/

open Lumii.SphereChart
namespace Lumii.PlaneCut.Control
noncomputable section
open Ram Input Direct

def chunk {α : Type} {n : ℕ} (f : α → Fin n → ℝ) (L : List α) (s : List ℝ) :=
  (L.length : ℝ) :: (flatten f L ++ s)

theorem chunk_eq {α : Type} {n : ℕ} (f : α → Fin n → ℝ)
    (hf : Function.Injective f) (hn : 0 < n) (L M : List α) (s t : List ℝ) :
    chunk f L s = chunk f M t ↔ L = M ∧ s = t := by
  simp only [chunk,List.cons.injEq,Nat.cast_inj]
  constructor
  · rintro ⟨hl,he⟩
    obtain ⟨eq,h⟩ := List.append_inj he (by simp only [flatten_length,hl])
    exact ⟨flatten_injective f hf hn eq,h⟩
  · rintro ⟨rfl,rfl⟩; exact ⟨rfl,rfl⟩

private def result (r : Meter) (s : List ℝ) :=
  r.answer.1 0 :: r.answer.1 1 :: r.answer.2 :: (r.spent : ℝ) :: (r.space : ℝ) :: s

private theorem result_eq (r a : Meter) (s t : List ℝ) :
    result r s = result a t ↔ r = a ∧ s = t := by
  rcases r with ⟨⟨x,v⟩,m,n⟩
  rcases a with ⟨⟨y,u⟩,i,j⟩
  simp only [result,List.cons.injEq,Nat.cast_inj,Meter.mk.injEq,Prod.mk.injEq,plane_eq_iff]
  tauto

private def pack (w : Pending) (s : List ℝ) :=
  (w.depth : ℝ) :: w.limit :: w.offset :: (w.localSpace : ℝ) ::
    result w.acc (chunk rowWords w.rows.data (chunk cellWords w.todo s))

private theorem pack_eq (v w : Pending) (s t : List ℝ) :
    pack v s = pack w t ↔ v = w ∧ s = t := by
  rcases v with ⟨n,⟨L,hL⟩,U,d,b,m,r⟩
  rcases w with ⟨n',⟨L',hL'⟩,U',d',b',m',r'⟩
  simp only [pack,List.cons.injEq,Nat.cast_inj,result_eq,
    chunk_eq _ rowWords_injective (by decide),chunk_eq _ cellWords_injective (by decide),
    Pending.mk.injEq,Block.mk.injEq]
  tauto

private def cell (c : Cell) (s : List ℝ) := List.ofFn (cellWords c) ++ s

private theorem cell_eq (c d : Cell) (s t : List ℝ) :
    cell c s = cell d t ↔ c = d ∧ s = t := by
  constructor
  · intro h
    obtain ⟨eq,he⟩ := List.append_inj (show List.ofFn (cellWords c) ++ s =
      List.ofFn (cellWords d) ++ t from h) (by simp only [List.length_ofFn])
    exact ⟨cellWords_injective (List.ofFn_injective eq),he⟩
  · rintro ⟨rfl,rfl⟩; rfl

private def bit (b : Bool) : ℝ := if b then 1 else 0

private theorem bit_eq (a b : Bool) : bit a = bit b ↔ a = b := by
  cases a <;> cases b <;> simp [bit]

private def buf (x : Buffer) (s : List ℝ) :=
  x.extra :: chunk rowWords x.rev (chunk rowWords x.rest s)

private theorem buf_eq (x y : Buffer) (s t : List ℝ) :
    buf x s = buf y t ↔ x = y ∧ s = t := by
  cases x; cases y
  simp only [buf,List.cons.injEq,chunk_eq _ rowWords_injective (by decide), Buffer.mk.injEq]
  tauto

private def job : Job → List ℝ → List ℝ
  | .start L, s => 0 :: chunk rowWords L s
  | .enter n D c d b a, s =>
    1 :: (n : ℝ) :: d :: b :: a.1 0 :: a.1 1 :: a.2 ::
      cell c (chunk rowWords D.data s)
  | .visit w, s => 2 :: pack w s
  | .done r, s => 3 :: result r s
  | .flow c b x, s => 4 :: bit b :: cell c (buf x s)

private def frame : Frame → List ℝ → List ℝ
  | .root a b, s => 0 :: (a : ℝ) :: (b : ℝ) :: s
  | .carry k, s => 1 :: (k : ℝ) :: s
  | .more w, s => 2 :: pack w s

private theorem job_unique (a b : Job) (s t : List ℝ) (h : job a s = job b t) :
    a = b ∧ s = t := by
  cases a <;> cases b <;> norm_num [job,chunk_eq _ rowWords_injective (by decide),
    pack_eq,result_eq,cell_eq,bit_eq,buf_eq] at h
  case enter.enter n D c d b a n' D' c' d' b' a' =>
    obtain ⟨rfl,rfl,rfl,hx,hy,hv,rfl,hr,ht⟩ := h
    have ha : a = a' := Prod.ext ((plane_eq_iff _ _).mpr ⟨hx,hy⟩) hv
    have hd : D = D' := by cases D; cases D'; dsimp at hr; cases hr; rfl
    exact ⟨by rw [ha,hd],ht⟩
  all_goals simp_all

private theorem frame_unique (a b : Frame) (s t : List ℝ) (h : frame a s = frame b t) :
    a = b ∧ s = t := by
  cases a <;> cases b <;> norm_num [frame,pack_eq] at h <;> simp_all

def stack : List Frame → List ℝ
  | [] => []
  | f :: S => frame f (stack S)

theorem stack_unique : Function.Injective stack := by
  intro S T
  induction S generalizing T with
  | nil => cases T with
    | nil => simp
    | cons f => cases f <;> simp [stack,frame]
  | cons f S ih =>
    cases T with
    | nil => cases f <;> simp [stack,frame]
    | cons g T =>
      intro h
      obtain ⟨rfl,he⟩ := frame_unique f g (stack S) (stack T) h
      rw [ih he]

def encode (x : State) := job x.1 (stack x.2)

theorem encode_injective : Function.Injective encode := by
  intro a b h
  obtain ⟨e,g⟩ := job_unique a.1 b.1 (stack a.2) (stack b.2) h
  exact Prod.ext e (stack_unique g)

private theorem pack_length (w : Pending) (s : List ℝ) :
    (pack w s).length = w.size+s.length := by
  simp only [pack,result,chunk,List.length_cons,List.length_append,flatten_length,Pending.size]
  omega

theorem stack_length (S : List Frame) : (stack S).length = saved S := by
  induction S with
  | nil => rfl
  | cons f S ih =>
    cases f <;> simp only [stack,frame,saved_cons,Frame.size,List.length_cons,pack_length,ih] <;> omega

theorem encode_length (s : State) : (encode s).length = size s := by
  rcases s with ⟨j,S⟩
  cases j <;> simp only [encode,size,job,cell,buf,result,chunk,Job.size,List.length_cons,
    List.length_ofFn,List.length_append,flatten_length,pack_length,stack_length] <;> omega

end
end Lumii.PlaneCut.Control
