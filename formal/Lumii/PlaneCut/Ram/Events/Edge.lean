import Lumii.PlaneCut.Ram.Events.Initial
import Lumii.PlaneCut.Ram.Events.Process
import Lumii.PlaneCut.Ram.Events.Pack
import Lumii.PlaneCut.Ram.Events.Reverse
import Lumii.PlaneCut.Ram.Dfs.ABI

/-!
One complete search of a wall or an arc. The original weighted rows
survive in their original order. In particular, a repeated event time
is a single score opportunity with all incident rows present.
-/

namespace Lumii.PlaneCut.Ram.Events
noncomputable section
open Input Direct Rewrite Sweep

private theorem seed_eq (z : Segment) (G : Groups) (x q : ℝ) :
    best (x,q) (runStream (fee z) z.hi G x q).1 = (runStream (fee z) z.hi G x q).1 := by
  have hr : best (x,q) (x,q) = (x,q) := by simp [best]
  cases G with
  | nil => exact hr
  | cons g G =>
    rcases g with ⟨t,Y⟩
    rw [runStream]
    dsimp only
    rw [← best_assoc,← best_assoc,hr]

def scan := (initial.seq process).seq (Part.line finish)

theorem scan_run (z : Segment) (D : Block) (b : ℝ) (s L A S : List ℝ) :
    let k := D.data.length
    let G := packStream (sorted z D.data)
    let m := (buckets z.hi G).length
    scan.Runs ⟨cut z ++ ((k:ℝ)::b::s),buckets z.hi G ++ L,A,flatten rowWords D.data ++ S⟩
      ⟨Dfs.ans (D.search b (.edge z)).answer ++ s,L,A,flatten rowWords D.data ++ S⟩
      (scan.size*(k+m+1)) (45+12*k+m+s.length+L.length+A.length+S.length+scan.size) := by
  let G := packStream (sorted z D.data)
  let x := gap z G
  let q := b+(D.data.map fun a => fee z a x).sum
  let B := flatten rowWords D.data ++ S
  let r := (runStream (fee z) z.hi G x q).1
  have ha := initial_run z D.data G b s L A S
  have hb := process_run z G (pack_filled _) x q (x,q) s L A B
  rw [seed_eq] at hb
  have hc := finish_run z r s L A B
  have he : (D.search b (.edge z)).answer = (Ram.path z r.1,r.2) := rfl
  dsimp only
  rw [he]
  refine ((ha.join hb).join hc).mono ?_ ?_
  · simp only [scan,Part.seq,Nat.add_mul,G]
    exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ (by omega))
      (Nat.mul_le_mul_left _ (by omega))) (Nat.le_mul_of_pos_right _ (by omega))
  · simp only [scan,Part.seq,B,G,List.length_append,flatten_length,max_le_iff]
    omega

def arrange := turn.seq pack

theorem arrange_run (z : Segment) (Y : List (ℝ × Row)) (s L A S : List ℝ) :
    arrange.Runs ⟨(Y.length:ℝ)::(cut z ++ s),flatten TapeSort.event6 Y ++ L,A,S⟩
      ⟨cut z ++ s,buckets z.hi (packStream Y) ++ L,A,S⟩
      (arrange.size*(Y.length+1))
      (39+12*Y.length+s.length+L.length+A.length+S.length+arrange.size) := by
  have ha := turn_run z Y s L A S
  have hb := pack_run z.hi Y (cut z ++ s) L A S
  refine (ha.join hb).mono ?_ ?_
  · simp only [arrange,Part.seq,Nat.add_mul]; exact le_rfl
  · simp only [arrange,Part.seq,List.length_append,cut_length,max_le_iff]; omega

def edge := (order.seq arrange).seq scan
def edgeFactor := factor+50+2*arrange.size+18*scan.size

private theorem edge_cost (k m n a b c : ℕ) (hn : n ≤ 2*k) (hm : m ≤ 8*n+3) :
    let t := (k+1)*(Nat.clog 2 k+1)
    a*t+b*(n+1)+c*(k+m+1) ≤ (a+50+2*b+18*c)*t := by
  have ht : k+1 ≤ (k+1)*(Nat.clog 2 k+1) := Nat.le_mul_of_pos_right _ (by omega)
  dsimp only
  have hb := Nat.mul_le_mul_left b (show n+1 ≤ 2*((k+1)*(Nat.clog 2 k+1)) by omega)
  have hc := Nat.mul_le_mul_left c (show k+m+1 ≤ 18*((k+1)*(Nat.clog 2 k+1)) by omega)
  rw [← Nat.mul_assoc b,Nat.mul_comm b 2] at hb
  rw [← Nat.mul_assoc c,Nat.mul_comm c 18] at hc
  rw [Nat.add_mul (a+50+2*b),Nat.add_mul (a+50),Nat.add_mul a]; omega

private theorem edge_space (k m n a b c s l r u : ℕ) (hn : n ≤ 2*k) (hm : m ≤ 8*n+3) :
    max (max (a*(k+1)+(s+1+1)+l+r+u) (39+12*n+(s+1+1)+l+r+(5*k+u)+b))
      (45+12*k+m+s+l+r+u+c) ≤ (a+50+2*b+18*c)*(k+1)+s+l+r+u := by
  rw [Nat.add_mul (a+50+2*b),Nat.add_mul (a+50),Nat.add_mul a,Nat.mul_succ (2*b),
    Nat.mul_succ (18*c)]
  omega

theorem edge_run (D : Block) (z : Segment) (b : ℝ) (s L A S : List ℝ) :
    let k := D.data.length
    edge.Runs ⟨(k:ℝ)::(cut z ++ (k:ℝ)::b::s),L,A,flatten rowWords D.data ++ S⟩
      ⟨Dfs.ans (D.search b (.edge z)).answer ++ s,L,A,flatten rowWords D.data ++ S⟩
      (edgeFactor*((k+1)*(Nat.clog 2 k+1))) (edgeFactor*(k+1)+s.length+L.length+A.length+S.length) := by
  let d := (D.data.length:ℝ)::b::s
  let Y := sorted z D.data
  have hn : Y.length ≤ 2*D.data.length := (sorted_length ..).le.trans (raw_bound ..)
  have hm := bucket_bound z.hi Y
  have ha := order_run z D.data d L A S
  have hb := arrange_run z Y d L A (flatten rowWords D.data ++ S)
  have hc := scan_run z D b s L A S
  refine ((ha.join hb).join hc).mono (edge_cost _ _ _ _ _ _ hn hm) ?_
  rw [List.length_append,flatten_length]
  exact edge_space _ _ _ _ _ _ _ _ _ _ hn hm

end
end Lumii.PlaneCut.Ram.Events
