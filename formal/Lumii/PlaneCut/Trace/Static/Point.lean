import Lumii.PlaneCut.Trace.Point
import Lumii.PlaneCut.Trace.Static.Compare

/-! Query-independent point expressions and existential tests on candidate pools. -/

open Lumii.SphereChart

namespace Lumii.PlaneCut.Trace.Static

structure Point (K : Type) [Channels K] where
  coord : Fin 2 → Term K

variable {K Q : Type} [Channels K] {v w : Position K Q}

namespace Point

def Rep (p : Point K) (V : Located v) : Prop :=
  ∀ i, (p.coord i).Rep (V.coord i)

def centre : Point Key := ⟨fun i => Term.slot (.coord i)⟩

def param : Point K := ⟨fun _ => Term.param⟩

def xy (t u : Term K) : Point K := ⟨fun i => if i = 0 then t else u⟩

def add (p r : Point K) : Point K := ⟨fun i => (p.coord i).add (r.coord i)⟩

def sub (p r : Point K) : Point K := ⟨fun i => (p.coord i).sub (r.coord i)⟩

def scale (p : Point K) (t : Term K) : Point K := ⟨fun i => t.mul (p.coord i)⟩

def turn (p : Point K) : Point K := xy (p.coord 1).neg (p.coord 0)

def normSq (p : Point K) : Term K := (p.coord 0).sq.add (p.coord 1).sq

def eq (p r : Point K) : Code K :=
  ((p.coord 0).eq (r.coord 0)).both ((p.coord 1).eq (r.coord 1))

theorem rep_centre : centre.Rep (Located.centre (Q := Q)) :=
  fun i => Term.rep_slot (.coord i)

theorem rep_param (x : Q → Plane) : (param (K := K)).Rep (Located.param x) :=
  fun i => Term.rep_param (fun q => x q i)

variable {a b : Scalar K Q} {t u : Term K} {ha : Value a} {hb : Value b}
  {p r : Point K} {V : Located v} {W : Located w}

theorem rep_xy (ht : t.Rep ha) (hu : u.Rep hb) : (xy t u).Rep (Located.xy ha hb) := by
  intro i
  fin_cases i
  · exact ht
  · exact hu

theorem Rep.add (hp : p.Rep V) (hr : r.Rep W) : (p.add r).Rep (V.add W) :=
  fun i => Term.Rep.add (hp i) (hr i)

theorem Rep.sub (hp : p.Rep V) (hr : r.Rep W) : (p.sub r).Rep (V.sub W) :=
  fun i => Term.Rep.sub (hp i) (hr i)

theorem Rep.scale (hp : p.Rep V) (ht : t.Rep ha) : (p.scale t).Rep (V.scale ha) :=
  fun i => ht.mul (hp i)

theorem Rep.turn (hp : p.Rep V) : p.turn.Rep V.turn := by
  intro i
  fin_cases i
  · exact Term.Rep.neg (hp 1)
  · exact hp 0

theorem Rep.normSq (hp : p.Rep V) : p.normSq.Rep V.normSq :=
  Term.Rep.copy (Term.Rep.add (Term.Rep.sq (hp 0)) (Term.Rep.sq (hp 1)))
    fun k q => (norm_sq_plane (v k q)).symm

theorem Rep.eq (hp : p.Rep V) (hr : r.Rep W) : Represents (p.eq r) (V.eq W) :=
  (Term.Rep.eq (hp 0) (hr 0)).both (Term.Rep.eq (hp 1) (hr 1))

end Point

/-- Compile a point test on all admitted candidates, without query data. -/
def Pool (K : Type) [Channels K] := (Point K → Code K) → Code K

namespace Pool

variable {X Y : Candidates K Q}

def Rep (p : Pool K) (A : Hits X) : Prop :=
  ∀ (P : K → Q → Plane → Prop)
    (h : ∀ v : Position K Q, Located v → Patterns (fun k q => P k q (v k q)))
    (f : Point K → Code K),
    (∀ {x : Point K} {v : Position K Q} {V : Located v}, x.Rep V → Represents (f x) (h v V)) →
    Represents (p f) (A P h)

def one (x : Point K) : Pool K := fun f => f x

def insert (x : Point K) (p : Pool K) : Pool K := fun f => (f x).either (p f)

def pair (x y : Point K) : Pool K := insert x (one y)

def union (p r : Pool K) : Pool K := fun f => (p f).either (r f)

def guard (d : Code K) (p : Pool K) : Pool K := fun f => d.neg.both (p f)

def filter (p : Pool K) (r : Point K → Code K) : Pool K :=
  fun f => p (fun x => (r x).both (f x))

variable {x y : Point K} {V : Located v} {W : Located w}
  {p r : Pool K} {A : Hits X} {B : Hits Y}

theorem rep_one (hx : x.Rep V) : (one x).Rep (Hits.one V) :=
  fun _ _ _ hf => hf hx

theorem rep_insert (hx : x.Rep V) (hp : p.Rep A) : (insert x p).Rep (Hits.insert V A) :=
  fun P h f hf => (hf hx).either (hp P h f hf)

theorem rep_pair (hx : x.Rep V) (hy : y.Rep W) : (pair x y).Rep (Hits.pair V W) :=
  rep_insert hx (rep_one hy)

theorem Rep.union (hp : p.Rep A) (hr : r.Rep B) : (p.union r).Rep (A.union B) :=
  fun P h f hf => (hp P h f hf).either (hr P h f hf)

theorem Rep.guard {R : Test K Q} {d : Code K} {D : Patterns R}
    (hp : p.Rep A) (hd : Represents d D) : (guard d p).Rep (Hits.guard D A) :=
  fun P h f hf => hd.neg.both (hp P h f hf)

theorem Rep.filter {R : K → Q → Plane → Prop}
    {D : ∀ v : Position K Q, Located v → Patterns (fun k q => R k q (v k q))}
    {g : Point K → Code K} (hp : p.Rep A)
    (hg : ∀ {x : Point K} {v : Position K Q} {V : Located v}, x.Rep V → Represents (g x) (D v V)) :
    (p.filter g).Rep (A.filter R D) :=
  fun P h f hf =>
    hp (fun k q x => R k q x ∧ P k q x) (fun v V => (D v V).both (h v V))
      (fun x => (g x).both (f x)) (fun hx => (hg hx).both (hf hx))

end Pool
end Lumii.PlaneCut.Trace.Static
