import Lumii.PlaneCut.Ram.Scan.Loop
import Lumii.PlaneCut.Ram.Scan.Protect
import Lumii.PlaneCut.Ram.Scan.Copy
import Lumii.PlaneCut.Ram.Group.Insert

/-!
Fixed finite programs for input grouping and child preparation. Both
programs terminate by exiting the ROM. A caller can also link the scan
after a copy loop to retain the parent's entire input on tape 2.
-/

namespace Lumii.PlaneCut.Ram
noncomputable section
open Input Device Control Direct

theorem Device.exited {r s : ℕ} {M : Device r s} {x : Store r s}
    (h : x.pc = M.rom.length) : M.step x = x := by
  simp only [Device.step,List.getElem?_eq_none h.ge]

namespace Scan

def scanner : Machine := ⟨code 0⟩

def initial (c : Cell) (L : List Row) (P : List ℝ) :=
  mem 0 (regs c (fun _ => 0)) [] (flatten rowWords L) [] P

/-- Stable sublist on tape 0, discarded weight on the operand stack,
empty scratch tape, and no access to the caller's tape at any step. -/
theorem scan_spec (c : Cell) (D : Block) (P : List ℝ) :
    let q := D.scan c.expand
    let k := D.data.length
    let x := initial c D.data P
    ∃ t ≤ 5293*k+3,
      (∀ i ≥ t, ∃ w, scanner.step^[i] x =
        mem scanner.rom.length (regs c w) [q.2] (flatten rowWords q.1.data) [] P) ∧
      ∀ i, (scanner.step^[i] x).tape 2 = P ∧
        (scanner.step^[i] x).width ≤ 76+5*k+P.length := by
  obtain ⟨w,hr⟩ := scan_trip c (fun _ => 0) (M := scanner) (a := 0)
    (fits_rom scanner) D.data P
  have hl : scanner.rom.length = 0+5285 := code_length 0
  rw [← hl] at hr
  obtain ⟨t,ht,he,hw⟩ := hr.extend (Device.exited rfl)
  exact ⟨t,ht,fun i hi => ⟨w,he i hi⟩,fun i => ⟨tape_preserved _ i,hw i⟩⟩

def childCode (a : ℕ) := Copy.code a ++ code (a+10)

theorem child_length (a : ℕ) : (childCode a).length = 5295 := by
  rw [childCode,List.length_append,Copy.code_length,code_length]

/-- The two copies at child launch are paid for by real transfers. -/
theorem child_trip {M : Machine} {a : ℕ} (h : M.Fits a (childCode a)) (c : Cell)
    (v : Fin 5 → ℝ) (D : Block) (P : List ℝ) :
    let q := D.scan c.expand
    let k := D.data.length
    ∃ w, Trip M.step Store.width (mem a (regs c v) [] (flatten rowWords D.data) [] P)
      (mem (a+5295) (regs c w) [q.2] (flatten rowWords q.1.data) []
        (flatten rowWords D.data ++ P)) (5343*k+5) (76+10*k+P.length) := by
  unfold childCode at h
  obtain ⟨u,hc⟩ := Copy.copy_spec h.left c v (flatten rowWords D.data) P
  have hg := h.right
  rw [Copy.code_length] at hg
  obtain ⟨w,hs⟩ := scan_trip c u hg D.data (flatten rowWords D.data ++ P)
  refine ⟨w,(hc.join hs).mono ?_ ?_⟩
  · rw [flatten_length]; omega
  · rw [List.length_append,flatten_length]; omega

end Scan

namespace Group
open Scan

def grouper : Machine := ⟨Group.code 0⟩

theorem group_trip {M : Machine} {a : ℕ} (h : M.Fits a (Group.code a))
    (v : Fin 15 → ℝ) (L : List Row) :
    ∃ w, Trip M.step Store.width (mem a v [] (flatten rowWords L) [] [])
      (mem (a+87) w [] (flatten rowWords (group L).1) [] [])
      (37*L.length+61*(group L).2+2) (55+5*L.length) := by
  have f := Group.wired h
  have h0 := Copy.move_trip f.rev v (flatten rowWords L) [] []
  obtain ⟨w,hg⟩ := f.group_trip v L []
  have hf : M.Fits (a+3) ([.pop 1 (a+87)] ++ (readCode a).tail) := f.read
  have he : M.step^[1] (mem (a+3) w [] (flatten rowWords (group L).1) [] []) =
      mem (a+87) w [] (flatten rowWords (group L).1) [] [] := hf.left.single _ rfl
  refine ⟨w,((h0.join hg).join (M.trip_of_eq he)).mono ?_ ?_⟩
  · rw [flatten_length]; omega
  · have := group_length_le L
    simp only [mem_width,flatten_length,List.length_nil]; omega

/-- The input appears only on tape 0. Registers and other stacks start empty. -/
theorem group_spec (L : List Row) :
    ∃ t ≤ 61*L.length^2+37*L.length+2, ∃ w,
      (∀ i ≥ t, grouper.step^[i] (Store.start L) =
        mem grouper.rom.length w [] (flatten rowWords (Block.ofList L).data) [] []) ∧
      ∀ i, (grouper.step^[i] (Store.start L)).width ≤ 55+5*L.length := by
  have hstart : (Store.start L : Mem) =
      mem 0 (fun _ => 0) [] (flatten rowWords L) [] [] := by
    unfold Store.start mem
    congr 1
    funext j; fin_cases j <;> rfl
  obtain ⟨w,h⟩ := group_trip (M := grouper) (a := 0) (fits_rom grouper) (fun _ => 0) L
  have hl : grouper.rom.length = 0+87 := Group.code_length 0
  rw [← hl,← hstart] at h
  obtain ⟨t,ht,he,hw⟩ := h.extend (Device.exited rfl)
  exact ⟨t,by have := group_tests_le L; omega,w,he,hw⟩

end Group
end
end Lumii.PlaneCut.Ram
