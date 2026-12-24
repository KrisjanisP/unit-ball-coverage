import Lumii.Driver.Threshold

/-!
Save the original length and rows under an encoder and an external
call. The packed answer becomes the header of the restored tape.
The source type need not agree with its fixed-width representation.
-/

open Lumii.PlaneCut.Ram Lumii.PlaneCut.Ram.Scan Lumii.PlaneCut.Ram.Rewrite
open Lumii.Reduction

namespace Lumii.Driver
noncomputable section

theorem protect_rows {I B H : Type} [Pack B] [Pack H]
    (M : Machine) (cM : ℕ)
    (repr : (n : ℕ) → (Fin n → I) → Fin n → B)
    (input : (n : ℕ) → (Fin n → I) → Stacks)
    (hM : ∀ (n : ℕ) (p : Fin n → I),
      RunsOn M (start () (repr n p)) (input n p) (cM * (n + 1)) (cM * (n + 1))) :
    ∃ (E A : Part) (C : ℕ), 0 < C ∧
      ∀ (n : ℕ) (p : Fin n → I) (x : H) (P : Machine) (t s : ℕ),
        RunsOn P (input n p) ⟨words x,[],[],[]⟩ t s →
        ((E.seq (call P)).seq A).Runs (start () (repr n p)) (start x (repr n p))
          (t + C*(n+1)) (s + C*(n+1)) := by
  let X := Σ n : ℕ, (Fin n → I) × H
  let m := fun z : X => z.1
  let b := fun z : X => repr z.1 z.2.1
  let h := fun z : X => z.2.2
  let V := tape (order m) b
  let U := tape (order m) (fun _ _ => ())
  obtain ⟨B',cB,hB⟩ := backup (a := blank X) (b := b) (c := b) (order m)
    (Circuit.refl (fun u : Σ z, Fin (m z) => ((),b u.1 u.2))).snd
  have i := Circuit.refl (fun z : X => (m z : ℝ))
  obtain ⟨N,cN,hN⟩ := header (i.pair i) V 1
  have j := Circuit.refl (fun z : X => (h z,(m z : ℝ)))
  obtain ⟨S,cS,hS⟩ := header (j.snd.pair j.fst) U 1
  obtain ⟨R,cR,hR⟩ := recover (order m) h b (fun _ _ => ())
  refine ⟨(B'.seq N).seq (call M),S.seq R,cB+cN+cM+cS+cR+width B+62,by omega,
    fun n p x P t s run => ?_⟩
  let z : X := ⟨n,p,x⟩
  let L := rows (V z)
  have back := hB z []
  have dup := hN z L
  have enc := (hM n p).relocate ((n : ℝ) :: L)
  have mid := run.relocate ((n : ℝ) :: L)
  have swap := hS z L
  have restoreRows := hR z []
  simp only [layout,saved,frame,blank,len,U,L,V,tape,order,m,b,h,z,
    List.length_map,List.length_finRange,words_unit,words_prod,words_real,rows_unit,
    List.append_assoc,List.nil_append,List.cons_append,List.append_nil,List.length_nil,List.length_cons,
    rows_length,pow_one,Nat.add_zero] at back dup enc mid swap restoreRows
  refine ((((back.join dup).join enc).join mid).join (swap.join restoreRows)).mono ?_ ?_ <;>
    simp only [Nat.add_mul,Nat.mul_succ] <;> omega

theorem location_link {D : ℕ} (hd : 2 ≤ D) :
    ∃ (E A : Part) (C : ℕ), 0 < C ∧
      ∀ (n : ℕ) (p : Fin n → Fin D → ℤ) (x : Vec D) (P : Machine) (t s : ℕ),
        RunsOn P (start () (encoded hd p)) ⟨words x,[],[],[]⟩ t s →
        ((E.seq (call P)).seq A).Runs (start () (points p)) (start x (points p))
          (t + C*(n+1)) (s + C*(n+1)) := by
  obtain ⟨M,C,_,hM⟩ := encoding_machine hd
  exact protect_rows M C (fun _ p => points p) (fun _ p => start () (encoded hd p)) hM

end
end Lumii.Driver
