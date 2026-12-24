import Lumii.PlaneCut.Ram.Generator.Stream
import Lumii.PlaneCut.Ram.Unroll.Recipe

/-!
Compile a direct recipe into loops over key addresses. A gate keeps its
captured ports relative to the frame where it was built. Its consumer
supplies both their new addresses and the expressions for the query slot.
-/

namespace Lumii.PlaneCut.Ram.Generator
open Trace Pad Masks

variable {K : Type} [Channels K]

private def slotOK (K : Type) [Channels K] : Matches Pins K := fun E p k =>
  ∀ x, Unroll.Coords (E.read x) (fun i => .load (p i)) (k x)

private theorem moved {E D : Env} {r : Fin E.n → Fin D.n} {u : D.Dom → E.Dom}
    {p : Pins E.n} {k : E.Dom → K} (hp : slotOK K E p k) (hr : Reads D E r u) (x : D.Dom) :
    Unroll.Coords (D.read x) (fun i => .load (r (p i))) (k (u x)) :=
  fun i => (hr x (p i)).trans (hp (u x) i)

private def pairPins (n m : ℕ) (r : Fin n → Fin m) (p : Pins n) (q : Pins m) : Pins m :=
  fun i => if i % 2 = 0 then r (p (i / 2)) else q (i / 2)

private theorem square {F : List Key → List K} {c : Stream Pins} (hc : Streams (slotOK K) F c) :
    Streams (slotOK (K × K)) (fun L => F L ×ˢ F L) (Stream.product c c pairPins) := by
  have h := hc.product (R := slotOK (K × K)) hc pairPins Prod.mk (by
    intro E D r u hr p q a b hp hq x
    have he : (fun i => Expr.load (pairPins E.n D.n r p q i)) =
        Unroll.interleave (fun i => .load (r (p i))) (fun i => .load (q i)) := by
      funext i
      unfold pairPins Unroll.interleave
      split <;> rfl
    rw [he]
    exact (moved hp hr x).pair (hq x))
  have he (L : List Key) : ((F L).product (F L)).map (fun p => (p.1,p.2)) = F L ×ˢ F L :=
    List.map_id _
  simpa only [he] using h

private abbrev GateTerm (n : ℕ) :=
  ∀ m : ℕ, (Fin n → Fin m) → (ℕ → Expr m) → Expr m

private def gateOK (K : Type) [Channels K] : Matches GateTerm (Gate .direct K) := fun E t g =>
  ∀ (D : Env) (r : Fin E.n → Fin D.n) (u : D.Dom → E.Dom), Reads D E r u →
    ∀ (x : D.Dom) (s : ℕ → Expr D.n) (k : K), Unroll.Coords (D.read x) s k →
      ((t D.n r s).yes (D.read x) ↔ (g (u x)).read k = true)

private def bitStream (b : Bool) : Stream GateTerm :=
  Stream.const fun _ _ _ _ => if b then .one else .zero

private def negTerm (n : ℕ) (t : GateTerm n) : GateTerm n :=
  fun m r s => Unroll.notE (t m r s)

private def joinTerms (j : Join) (n m : ℕ) (r : Fin n → Fin m)
    (t : GateTerm n) (w : GateTerm m) : GateTerm m :=
  fun l b s => Unroll.combine j (t l (b ∘ r) s) (w l b s)

private def fixTerm (n m : ℕ) (r : Fin n → Fin m) (p : Pins n) (t : GateTerm m) : GateTerm m :=
  fun l b s => Unroll.notE (t l b (Unroll.interleave s fun i => .load (b (r (p i)))))

private def gateStream : {K : Type} → [Channels K] → Recipe .direct K → Stream Pins → Stream GateTerm
  | _, _, @Recipe.one _ _ _ a, _ => Stream.const fun _ _ _ s => Unroll.basic a s
  | _, _, @Recipe.wild _ _ _, _ => Stream.append (bitStream true) (bitStream false)
  | _, _, @Recipe.neg _ _ _ a, c => Stream.map (gateStream a c) negTerm
  | _, _, @Recipe.pair _ _ _ j a b, c =>
    Stream.product (gateStream a c) (gateStream b c) (joinTerms j)
  | _, _, @Recipe.pivot _ _ _ a, c =>
    Stream.append (bitStream false)
      (Stream.product c (gateStream a (Stream.product c c pairPins)) fixTerm)

private theorem bitStream_spec (b : Bool) :
    Streams (gateOK K) (fun _ => [.bit b]) (bitStream b) := by
  apply Streams.const
  intro E D r u hr x s k hk
  cases b <;> simp [Expr.yes, Expr.val, Gate.read]

private theorem gateStream_spec (a : Recipe .direct K) {F : List Key → List K}
    {c : Stream Pins} (hc : Streams (slotOK K) F c) :
    Streams (gateOK K) (fun L => a.build (F L)) (gateStream a c) := by
  induction a generalizing c with
  | one a =>
    exact Streams.const _ a.gate fun _ _ _ _ _ _ s k hk => Unroll.basic_correct a s k hk
  | wild => exact (bitStream_spec true).append (bitStream_spec false)
  | neg a ih =>
    refine (ih hc).map negTerm Gate.neg ?_
    intro E t g ht D r u hr x s k hk
    simp [negTerm, ht D r u hr x s k hk, Gate.read]
  | pair j a b ia ib =>
    refine (ia hc).product (ib hc) (joinTerms j) (Gate.combine j) ?_
    intro E D r u hr t w g h ht hw B b v hb x s k hk
    cases j <;> simp [joinTerms, Unroll.combine, ht B _ _ (hr.comp hb) x s k hk,
      hw B b v hb x s k hk, Gate.read, Join.bit]
  | pivot a ih =>
    refine (bitStream_spec false).append (hc.product (ih (square hc)) fixTerm Gate.fix ?_)
    intro E D r u hr p t y g hp ht B b v hb x s k hk
    have h := ht B b v hb x _ _ (hk.pair (moved hp (hr.comp hb) x))
    simpa [fixTerm, Gate.read] using not_congr h

private theorem keyStream_spec : Streams (slotOK Key) (fun L => L) Stream.keys := by
  apply Streams.keys
  intro E x i
  change Fin.append (E.read x.1) (backward x.2) (newPins E.n i) = _
  rw [newPins, Fin.append_right, read_key]
  split_ifs <;> rfl

-- The query is appended in forward order, unlike a saved pivot in `push`.
private def query (m : ℕ) (i : ℕ) : Expr (m+3) :=
  .load (Fin.natAdd m (if i = 0 then (0 : Fin 3) else if i = 1 then 1 else 2))

private def writeGate (m : ℕ) (g : GateTerm m) : Part × ℕ :=
  let test := g (m+3) (Fin.castAdd 3) (query m)
  let p := single (Unroll.chooseE test .one .zero)
  (p,p.size+33)

private theorem writeGate_spec {E : Env} {t : GateTerm E.n} {g : E.Dom → Gate .direct Key}
    (ht : gateOK Key E t g) :
    Emits E (fun x L => [L.filter (g x).read]) (writeGate E.n t).1 (writeGate E.n t).2 := by
  have hr : Reads (testEnv E) E (Fin.castAdd 3) (fun x => x.1) := fun _ _ => Fin.append_left ..
  apply Emits.singleton (f := fun x => (g x).read)
  intro x k
  have hk : Unroll.Coords ((testEnv E).read (x,k)) (query E.n) k := by
    intro i
    simp only [testEnv, query, Expr.val, Fin.append_right, read_key]
    split_ifs <;> rfl
  have h := ht _ _ _ hr (x,k) _ _ hk
  simp only [testEnv] at h
  simp only [Unroll.val_chooseE, h, Expr.val, flag]

/-- Generate all raw mask rows and a cost coefficient from the recipe alone. -/
def rawCode (a : Recipe .direct Key) : Part × ℕ :=
  gateStream a Stream.keys 0 fun m _ g => writeGate m g

theorem rawCode_spec (a : Recipe .direct Key) :
    Emits nil (fun _ L => a.rows L) (rawCode a).1 (rawCode a).2 := by
  have h := gateStream_spec a keyStream_spec nil (fun m _ g => writeGate m g)
    (fun _ g L => [L.filter g.read]) (fun _ _ _ _ _ _ hg => writeGate_spec hg)
  apply h.congr
  intro _ L
  simp only [Recipe.rows]
  induction a.build L with
  | nil => rfl
  | cons g X ih => rw [List.flatMap_cons, List.singleton_append, List.map_cons, ih]

end Lumii.PlaneCut.Ram.Generator
