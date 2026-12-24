import Lumii.PlaneCut.Ram.Generator.Each
import Lumii.PlaneCut.Ram.Generator.Emit

/-!
Compile an ordered enumeration into a part and its cost coefficient.
The continuation receives the addresses of the caller's ports in the
current frame, together with the item to consume. Only the correctness
predicate refers to the values stored at those addresses.
-/

namespace Lumii.PlaneCut.Ram.Generator

universe u v w

abbrev Stream (T : ℕ → Type) :=
  ∀ n : ℕ, (∀ m : ℕ, (Fin n → Fin m) → T m → Part × ℕ) → Part × ℕ

def Reads (D E : Env) (r : Fin E.n → Fin D.n) (u : D.Dom → E.Dom) : Prop :=
  ∀ x i, D.read x (r i) = E.read (u x) i

theorem Reads.id (E : Env) : Reads E E id id := fun _ _ => rfl

theorem Reads.comp {B D E : Env} {r : Fin E.n → Fin D.n} {s : Fin D.n → Fin B.n}
    {u : D.Dom → E.Dom} {v : B.Dom → D.Dom} (hr : Reads D E r u) (hs : Reads B D s v) :
    Reads B E (s ∘ r) (u ∘ v) :=
  fun x i => (hs x (r i)).trans (hr (v x) i)

abbrev Matches (T : ℕ → Type) (α : Type u) := ∀ E : Env, T E.n → (E.Dom → α) → Prop

def Streams {T : ℕ → Type} {α : Type u} (P : Matches T α) (F : List Key → List α)
    (c : Stream T) : Prop :=
  ∀ (E : Env) (k : ∀ m : ℕ, (Fin E.n → Fin m) → T m → Part × ℕ)
      (g : E.Dom → α → List Key → Halve.Masks),
    (∀ (D : Env) (r : Fin E.n → Fin D.n) (u : D.Dom → E.Dom), Reads D E r u →
      ∀ (t : T D.n) (a : D.Dom → α), P D t a →
        Emits D (fun x L => g (u x) (a x) L) (k D.n r t).1 (k D.n r t).2) →
    Emits E (fun x L => (F L).flatMap (fun a => g x a L)) (c E.n k).1 (c E.n k).2

theorem Emits.congr {E : Env} {f g : Rows E} {p : Part} {c : ℕ}
    (h : Emits E f p c) (he : ∀ x L, f x L = g x L) : Emits E g p c :=
  (show f = g from funext fun x => funext (he x)) ▸ h

variable {T U V : ℕ → Type} {α : Type u} {β : Type v} {γ : Type w}
  {P : Matches T α} {Q : Matches U β} {R : Matches V γ}
  {F G : List Key → List α} {H : List Key → List β}
  {c d : Stream T} {e : Stream U}

def Stream.const (a : ∀ n, T n) : Stream T := fun n k => k n id (a n)

theorem Streams.const (t : ∀ n, T n) (a : α) (h : ∀ E : Env, P E (t E.n) (fun _ => a)) :
    Streams P (fun _ => [a]) (Stream.const t) := by
  intro E k g hk
  exact (hk E id id (.id _) _ _ (h E)).congr (by intro x L; rw [List.flatMap_singleton]; rfl)

def Stream.append (c d : Stream T) : Stream T := fun n k =>
  let p := c n k
  let q := d n k
  (p.1.seq q.1,p.2+q.2+4)

theorem Streams.append (hc : Streams P F c) (hd : Streams P G d) :
    Streams P (fun L => F L ++ G L) (Stream.append c d) := by
  intro E k g hk
  exact ((hc E k g hk).append (hd E k g hk)).congr (by intros; rw [List.flatMap_append])

def Stream.map (c : Stream T) (f : ∀ n, T n → U n) : Stream U := fun n k =>
  c n fun m r t => k m r (f m t)

theorem Streams.map (hc : Streams P F c) (f : ∀ n, T n → U n) (g : α → β)
    (h : ∀ (E : Env) (t : T E.n) (a : E.Dom → α), P E t a → Q E (f E.n t) (fun x => g (a x))) :
    Streams Q (fun L => (F L).map g) (Stream.map c f) := by
  intro E k z hk
  have hr := hc E (fun m r t => k m r (f m t)) (fun x a => z x (g a))
    (fun D r u hu t a ha => hk D r u hu _ _ (h D t a ha))
  exact hr.congr (by intro x L; rw [List.flatMap_map])

def Stream.product (c : Stream T) (d : Stream U)
    (f : ∀ n m, (Fin n → Fin m) → T n → U m → V m) : Stream V := fun n k =>
  c n fun l r t => d l fun m s w => k m (s ∘ r) (f l m s t w)

theorem Streams.product (hc : Streams P F c) (he : Streams Q H e)
    (f : ∀ n m, (Fin n → Fin m) → T n → U m → V m) (g : α → β → γ)
    (h : ∀ (E D : Env) (r : Fin E.n → Fin D.n) (u : D.Dom → E.Dom), Reads D E r u →
      ∀ t w a b, P E t a → Q D w b → R D (f E.n D.n r t w) (fun x => g (a (u x)) (b x))) :
    Streams R (fun L => ((F L).product (H L)).map (fun p => g p.1 p.2))
      (Stream.product c e f) := by
  intro E k z hk
  have hr := hc E (fun l r t => e l fun m s w => k m (s ∘ r) (f l m s t w))
    (fun x a L => (H L).flatMap fun b => z x (g a b) L) (by
      intro D r u hu t a ha
      exact he D (fun m s w => k m (s ∘ r) (f D.n m s t w)) (fun x b => z (u x) (g (a x) b))
        fun B s v hv w b hb => hk B _ _ (hu.comp hv) _ _ (h D B s v hv t w a b ha hb))
  exact hr.congr (by intro x L; simp only [List.flatMap_map,List.product,List.flatMap_assoc])

abbrev Pins (n : ℕ) := ℕ → Fin n

def newPins (n : ℕ) : Pins (n+3) := fun i =>
  Fin.natAdd n (Fin.rev (if i = 0 then (0 : Fin 3) else if i = 1 then 1 else 2))

def Stream.keys : Stream Pins := fun n k =>
  let p := k (n+3) (Fin.castAdd 3) (newPins n)
  (duplicate.seq (iterate p.1),duplicate.size+price p.2+Part.countGate.size+48)

theorem Streams.keys {P : Matches Pins Key}
    (h : ∀ E : Env, P (push E) (newPins E.n) (fun x => x.2)) :
    Streams P (fun L => L) Stream.keys := by
  intro E k g hk
  have hr : Reads (push E) E (Fin.castAdd 3) (fun x => x.1) := fun _ _ => Fin.append_left ..
  exact Emits.each (E := E) (hk _ _ _ hr _ _ (h E))

end Lumii.PlaneCut.Ram.Generator
