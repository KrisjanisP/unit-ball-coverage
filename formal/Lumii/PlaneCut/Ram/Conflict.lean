import Lumii.PlaneCut.Ram.Scalar

/-!
Compile the open conflict test once, with thirteen scalar inputs: the two
end abscissae, two four-word sides, and the query circle. A flat side
uses the same candidate twice. A concentric side produces the query
centre twice; this point is already the first candidate. The guards in
the machine therefore suffice even for these two exceptional cases.
-/

open Lumii.SphereChart
namespace Lumii.PlaneCut.Ram
noncomputable section
open Direct

namespace Conflict

def sign : Side → ℝ
  | .flat _ => 0
  | .arc _ u => if u then 1 else -1

def centre : Side → Plane
  | .flat y => point 0 y
  | .arc k _ => k.1

def rad : Side → ℝ
  | .flat _ => 0
  | .arc k _ => k.2

def input (c : Trapezoid) (k : Key) : Fin 13 → ℝ :=
  ![c.band.lo,c.band.hi,
    sign c.bottom,centre c.bottom 0,centre c.bottom 1,rad c.bottom,
    sign c.top,centre c.top 0,centre c.top 1,rad c.top,
    k.1 0,k.1 1,k.2]

abbrev E := Expr 13
abbrev XY := E × E
def xy (v : Fin 13 → ℝ) (p : XY) : Plane := point (p.1.val v) (p.2.val v)

structure Ports where
  tag : E
  x : E
  y : E
  r : E

def bottom : Ports := ⟨.load 2,.load 3,.load 4,.load 5⟩
def top : Ports := ⟨.load 6,.load 7,.load 8,.load 9⟩
def z : XY := (.load 10,.load 11)

def Ports.bound (p : Ports) (v : Fin 13 → ℝ) (s : Side) :=
  p.tag.val v = sign s ∧ p.x.val v = centre s 0 ∧ p.y.val v = centre s 1 ∧ p.r.val v = rad s

theorem bottom_bound (c : Trapezoid) (k : Key) : bottom.bound (input c k) c.bottom :=
  ⟨rfl,rfl,rfl,rfl⟩
theorem top_bound (c : Trapezoid) (k : Key) : top.bound (input c k) c.top :=
  ⟨rfl,rfl,rfl,rfl⟩

def Ports.ordinate (p : Ports) (a : E) : E :=
  p.y.add (p.tag.mul (p.r.sub (a.sub p.x).sq).root)

theorem Ports.ordinate_eq {p : Ports} {v : Fin 13 → ℝ} {s : Side}
    (h : p.bound v s) (a : E) :
    (p.ordinate a).val v = s.height (a.val v) := by
  obtain ⟨ht,hx,hy,hr⟩ := h
  simp only [ordinate,Expr.sq,Expr.val,ht,hx,hy,hr,← sq]
  cases s with
  | flat => simp [sign,centre,Side.height,point]
  | arc => rfl

theorem lower (c : Trapezoid) (k : Key) (a : E) :
    (bottom.ordinate a).val (input c k) = c.band.lower (a.val (input c k)) := by
  rw [c.lower,Ports.ordinate_eq (bottom_bound c k)]

theorem upper (c : Trapezoid) (k : Key) (a : E) :
    (top.ordinate a).val (input c k) = c.band.upper (a.val (input c k)) := by
  rw [c.upper,Ports.ordinate_eq (top_bound c k)]

def ends (a : E) : List XY := [(a,bottom.ordinate a),(a,top.ordinate a),(a,z.2)]

theorem ends_iff (c : Trapezoid) (k : Key) (a : E) (x : Plane) :
    x ∈ (ends a).map (xy (input c k)) ↔
      x ∈ Trapezoid.endSites c.band k.1 (a.val (input c k)) := by
  simp only [ends,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false,
    xy,lower,upper,Trapezoid.endSites,Finset.mem_insert,Finset.mem_singleton]
  rfl

def Ports.sites (p : Ports) : List XY :=
  let t := (p.r.div (Expr.dist z.1 z.2 p.x p.y)).root
  let dx := t.mul (z.1.sub p.x)
  let dy := t.mul (z.2.sub p.y)
  let sel := fun (a b : E) => Expr.le p.tag.sq .zero a b
  [(sel z.1 (p.x.add dx),sel p.y (p.y.add dy)),
   (sel z.1 (p.x.sub dx),sel p.y (p.y.sub dy))]

private theorem offset_plus (a b : Plane) (t : ℝ) :
    point (a 0 + t*(b 0-a 0)) (a 1 + t*(b 1-a 1)) = a + t • (b-a) := by
  rw [plane_eq_iff]
  simp [point,PiLp.add_apply,PiLp.smul_apply,PiLp.sub_apply]

private theorem offset_minus (a b : Plane) (t : ℝ) :
    point (a 0 - t*(b 0-a 0)) (a 1 - t*(b 1-a 1)) = a - t • (b-a) := by
  rw [plane_eq_iff]
  simp [point,PiLp.sub_apply,PiLp.smul_apply]

theorem Ports.sites_iff {p : Ports} {s : Side} (c : Trapezoid) (k : Key)
    (h : p.bound (input c k) s) (x : Plane) :
    x = k.1 ∨ x ∈ p.sites.map (xy (input c k)) ↔ x = k.1 ∨ x ∈ s.sites k.1 := by
  obtain ⟨ht,hx,hy,hr⟩ := h
  have h0 : z.1.val (input c k) = k.1 0 := rfl
  have h1 : z.2.val (input c k) = k.1 1 := rfl
  simp only [sites,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false,
    xy,Expr.sq,Expr.val,Expr.val_dist,ht,hx,hy,hr,h0,h1,← sq]
  cases s with
  | flat y => simp [centre,sign,point,Side.sites]
  | arc a u =>
    have hpos : ¬sign (.arc a u)^2 ≤ 0 := by cases u <;> norm_num [sign]
    simp only [hpos,↓reduceIte,centre,rad,offset_plus,offset_minus]
    by_cases he : k.1 = a.1
    · simp [he,Side.sites]
    · simp only [Side.sites,he,↓reduceIte,radial,norm_sq_plane,PiLp.sub_apply,
        Finset.mem_insert,Finset.mem_singleton]

def sites : List XY :=
  z :: (ends (.load 0) ++ ends (.load 1) ++ (bottom.sites ++ top.sites))

theorem sites_iff (c : Trapezoid) (k : Key) (x : Plane) :
    x ∈ sites.map (xy (input c k)) ↔ x ∈ c.raw k.1 := by
  have hz : xy (input c k) z = k.1 := Wall.point_eq k.1
  have hl : (Expr.load 0).val (input c k) = c.band.lo := rfl
  have hr : (Expr.load 1).val (input c k) = c.band.hi := rfl
  simp only [sites,List.map_cons,List.map_append,List.mem_cons,List.mem_append,
    hz,ends_iff,hl,hr,Trapezoid.raw,Finset.mem_insert,Finset.mem_union]
  have hb := Ports.sites_iff c k (bottom_bound c k) x
  have ht := Ports.sites_iff c k (top_bound c k) x
  tauto

def enclosed (p : XY) : E :=
  .both (.weak (.load 0) p.1) (.both (.weak p.1 (.load 1))
    (.both (.weak (bottom.ordinate p.1) p.2) (.weak p.2 (top.ordinate p.1))))

theorem enclosed_iff (c : Trapezoid) (k : Key) (p : XY) :
    (enclosed p).yes (input c k) ↔ xy (input c k) p ∈ c.band.closed := by
  simp only [enclosed,Expr.yes_both,Expr.yes_weak,lower,upper]
  rfl

def occurs (cmp : E → E → E) : E :=
  Expr.any sites (fun p => (enclosed p).both
    (cmp (Expr.dist p.1 p.2 z.1 z.2) (.load 12)))

theorem occurs_iff (c : Trapezoid) (k : Key) (cmp : E → E → E) (rel : ℝ → ℝ → Prop)
    (h : ∀ a b, (cmp a b).yes (input c k) ↔ rel (a.val (input c k)) (b.val (input c k))) :
    (occurs cmp).yes (input c k) ↔ ∃ x ∈ c.tests k.1, rel (‖x-k.1‖^2) k.2 := by
  have hd (p : XY) : (Expr.dist p.1 p.2 z.1 z.2).val (input c k) =
      ‖xy (input c k) p - k.1‖^2 := by
    rw [Expr.val_dist,norm_sq_plane]; rfl
  have hR : (Expr.load 12).val (input c k) = k.2 := rfl
  simp only [occurs,Expr.yes_any,Expr.yes_both,enclosed_iff,h,hd,hR,
    Trapezoid.tests,Finset.mem_filter,← sites_iff c k,List.mem_map]
  constructor
  · rintro ⟨p,hp,hc,hr⟩
    exact ⟨_,⟨⟨p,hp,rfl⟩,hc⟩,hr⟩
  · rintro ⟨_,⟨⟨p,hp,rfl⟩,hc⟩,hr⟩
    exact ⟨p,hp,hc,hr⟩

def test : E := .both (occurs Expr.strict) (occurs (fun a b => Expr.strict b a))
def check (c : Trapezoid) (k : Key) : Bool := decide (1 ≤ test.compute (input c k))

theorem test_size : test.code.length = 4965 := by rw [Expr.code_length]; decide

theorem check_iff (c : Trapezoid) (k : Key) : check c k = true ↔ c.reaches k := by
  rw [check,decide_eq_true_eq,Expr.compute_eq]
  change test.yes (input c k) ↔ _
  rw [test,Expr.yes_both,occurs_iff c k _ (· < ·) (fun _ _ => Expr.yes_strict ..),
    occurs_iff c k _ (fun d r => r < d) (fun _ _ => Expr.yes_strict ..)]
  rfl

/-- Every prefix succeeds, including those evaluated before a conditional
selection. A final threshold comparison gives the open-conflict bit. -/
theorem check_stack (c : Trapezoid) (k : Key) :
    (∃ x, run (input c k) test.code [] = some [x] ∧ (1 ≤ x ↔ c.reaches k)) ∧
      ∀ p : List (Inst 13), p <+: test.code →
        ∃ s, run (input c k) p [] = some s ∧ s.length ≤ 4965 := by
  have h := check_iff c k
  rw [check,decide_eq_true_eq,Expr.compute_eq] at h
  rw [← test_size]
  exact ⟨⟨_,Expr.run_code _ _ _,h⟩,
    fun p hp => by simpa using test.prefix_bound (input c k) [] p hp⟩

end Conflict
end
end Lumii.PlaneCut.Ram
