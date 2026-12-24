import Lumii.PlaneCut.Weighted.Execute
import Lumii.PlaneCut.Ram.Probe
import Lumii.PlaneCut.Control.Trip

/-!
An iterative controller for the weighted search. A transition performs
one local task, such as a split, one row of a child scan, or a return. A suspended
split saves the parent rows, the remaining cells and scalar state.
The transient workspace of each local task is separate.
-/

namespace Lumii.PlaneCut.Control
noncomputable section
open Input Direct

structure Pending where
  depth : ℕ
  rows : Block
  todo : List Cell
  limit : ℝ
  offset : ℝ
  localSpace : ℕ
  acc : Meter

/-- In the first pass, `rev` holds kept rows in reverse order and `rest`
is the unread suffix. In the second pass we transfer `rev` to `rest`,
one row per transition. The invariant certifies both directions. -/
structure Buffer where
  rev : List Row
  rest : List Row
  extra : ℝ
  valid : ((rev.reverse ++ rest).map Row.key).Nodup

private theorem discard {A L : List Row} {r : Row}
    (h : ((A.reverse ++ (r::L)).map Row.key).Nodup) :
    ((A.reverse ++ L).map Row.key).Nodup :=
  h.sublist ((List.Sublist.cons r (List.Sublist.refl L)).append_left A.reverse |>.map _)

inductive Job where
  | start (L : List Row)
  | enter (n : ℕ) (D : Block) (c : Cell) (d b : ℝ) (acc : Answer)
  | visit (w : Pending)
  | flow (c : Cell) (drain : Bool) (x : Buffer)
  | done (r : Meter)

inductive Frame where
  | root (time slots : ℕ)
  | carry (k : ℕ)
  | more (w : Pending)

abbrev State := Job × List Frame

def beginAt (L : List Row) : State := (.start L,[])
def halt (r : Meter) : State := (.done r,[])

def tick (P : Program) : State → State
  | (.start L,S) =>
    let g := group L
    let D : Block := ⟨g.1,group_keys_nodup L⟩
    let k := D.data.length
    let t := 1 + 6*L.length + g.2
    let s := 5*(L.length+1)
    if k = 0 then (.done ⟨(0,0),t,s⟩,S) else
      let b := D.bound
      (.enter (Nat.log P.param.ρ k) D (Cell.save (Trapezoid.square b)) k 0
        (point b b,(D.data.map Row.outside).sum),.root t s :: S)
  | (.enter 0 D c _ b acc,S) =>
    let r := D.leaf c.expand b acc
    let t := 1+r.2+D.data.length
    (.done ⟨r.1,t,t⟩,S)
  | (.enter (n+1) D c limit b acc,S) =>
    let d := limit/P.param.ρ
    if (D.data.length : ℝ) ≤ d then
      (.enter n D c d b acc,.carry D.data.length :: S)
    else
      let z := P.stage D c.expand b acc
      (.visit ⟨n,D,z.children,d,b,z.space,⟨z.answer,z.spent,0⟩⟩,S)
  | (.visit ⟨_,_,[],_,_,s,r⟩,S) => (.done { r with space := s+r.space },S)
  | (.visit ⟨n,D,c::cs,d,b,s,r⟩,S) =>
    (.flow c false ⟨[],D.data,0,D.distinct⟩,.more ⟨n,D,cs,d,b,s,r⟩ :: S)
  | (.flow c false ⟨A,r::L,e,h⟩,S) =>
    if Ram.Conflict.check c.expand r.key then
      (.flow c false ⟨r::A,L,e,by simpa only [List.reverse_cons,List.append_assoc,
        List.singleton_append] using h⟩,S)
    else
      let p := Ram.Conflict.probe c.expand r.key
      (.flow c false ⟨A,L,e + r.pay p,discard h⟩,S)
  | (.flow c false ⟨A,[],e,h⟩,S) => (.flow c true ⟨A,[],e,h⟩,S)
  | (.flow c true ⟨r::A,L,e,h⟩,S) =>
    (.flow c true ⟨A,r::L,e,by simpa only [List.reverse_cons,List.append_assoc,
      List.singleton_append] using h⟩,S)
  | (.flow c true ⟨[],L,e,h⟩,.more w::S) =>
    (.enter w.depth ⟨L,h⟩ c w.limit (w.offset+e) w.acc.answer,.more w::S)
  | (.flow c true ⟨[],L,e,h⟩,S) => (.flow c true ⟨[],L,e,h⟩,S)
  | (.done r,.root t s :: S) => (.done ⟨r.answer,t+r.spent,s+r.space⟩,S)
  | (.done r,.carry k :: S) => (.done ⟨r.answer,1+k+r.spent,1+r.space⟩,S)
  | (.done r,.more w :: S) => (.visit { w with acc := w.acc.append r },S)
  | (.done r,[]) => halt r

theorem halt_fixed (P : Program) (r : Meter) : tick P (halt r) = halt r := rfl

/- These are lengths of the concrete serialization in `Encoding`. -/
def Pending.size (w : Pending) := 11 + 5*w.rows.data.length + 10*w.todo.length

def Job.size : Job → ℕ
  | .start L => 2+5*L.length
  | .enter _ D _ _ _ _ => 18+5*D.data.length
  | .visit w => 1+w.size
  | .flow _ _ x => 15 + 5*(x.rev.length + x.rest.length)
  | .done _ => 6

def Frame.size : Frame → ℕ
  | .root _ _ => 3
  | .carry _ => 2
  | .more w => 1+w.size

def saved (S : List Frame) := (S.map Frame.size).sum
def size (s : State) := s.1.size + saved s.2

@[simp] theorem saved_cons (f : Frame) (S : List Frame) :
    saved (f::S) = f.size + saved S := rfl

variable {P : Program} {s t u : State} {n m b c : ℕ}

def Travels (P : Program) (s t : State) (n b : ℕ) :=
  Trip (tick P) size s t n b

theorem Travels.mono (h : Travels P s t n b) (hn : n ≤ m) (hb : b ≤ c) :
    Travels P s t m c := Trip.mono h hn hb

theorem Travels.join (h : Travels P s t n b) (g : Travels P t u m c) :
    Travels P s u (n+m) (max b c) :=
  Trip.join h g

theorem Travels.before (s : State) (h : Travels P (tick P s) t n b) :
    Travels P s t (1+n) (max (size s) b) := Trip.before s h

theorem Travels.after (h : Travels P s t n b) :
    Travels P s (tick P t) (n+1) (max b (size (tick P t))) := by
  obtain ⟨k,hk,e,w⟩ := h
  refine ⟨k+1,by omega,by rw [Function.iterate_succ_apply',e],?_⟩
  intro i hi
  rcases Nat.eq_or_lt_of_le hi with rfl | hi
  · rw [Function.iterate_succ_apply',e]; exact le_max_right _ _
  exact (w i (by omega)).trans (le_max_left _ _)

theorem one (P : Program) (s : State) :
    Travels P s (tick P s) 1 (max (size s) (size (tick P s))) :=
  Trip.single (tick P) size s

end
end Lumii.PlaneCut.Control
