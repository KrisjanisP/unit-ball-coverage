import Lumii.PlaneCut.Ram.Local.Drawing
import Lumii.PlaneCut.Ram.Local.Read
import Lumii.PlaneCut.Ram.Local.Choose
import Lumii.PlaneCut.Ram.Local.Potential
import Lumii.PlaneCut.Ram.Local.Table
import Lumii.PlaneCut.Ram.Dfs.Plots

/-!
Compile the final bounded step of the splitter. Only the length of the
shortened list is bounded. The original size, depth, incumbent, offset
and geometry are numerical inputs; the last tape is an opaque suffix.
-/

namespace Lumii.PlaneCut.Ram.Local
noncomputable section
open Generator Filter Input Rewrite Direct

def Request.chosen (ρ j : ℕ) (u : Request) :=
  (Reduce.Table.select u.c.expand ρ j u.X (Trace.engine.finish u.X).1).1

def Request.done (ρ j : ℕ) (u : Request) : Stacks :=
  let H := u.chosen ρ j
  let F := Direct.cuts H u.c.expand
  let U := (Wall.drawing.pieces H u.c.expand).map Cell.save
  ⟨Boundary.frame F.length u.k u.b u.r
      (Boundary.ticket U.length u.k ρ u.n u.d u.b []),
    flatten cutWords F,flatten cellWords U.reverse,[]⟩

theorem chosen {ρ m : ℕ} (p : Path (source ρ m)) (j : ℕ) :
    Bunch p (Site p) (fun u => u.val.chosen ρ j) := by
  obtain ⟨hL,hc,_⟩ := decoded p
  refine select hL (fun u => u.val.c.expand) ρ j
    (fun u => (Trace.engine.finish u.val.X).1) ?_
  intro n A ha
  exact potential hL (finish hL) (fun _ _ => hc.meets) ρ _ n ha

theorem output {ρ m : ℕ} (p : Path (source ρ m)) (j : ℕ) :
    ∃ out : Quad (Expr (source ρ m).n),
      ∀ᶠ u in p.F, out.map (fun e => e.val ((source ρ m).read u)) = u.val.done ρ j := by
  obtain ⟨_,hc,hk,hn,hd,hb,hr,hv⟩ := decoded p
  have h := chosen p j
  obtain ⟨hf,ha⟩ := hc.cuts h
  obtain ⟨hu,hw⟩ := hc.children h
  have ht : Series p (Number p) (fun u => (u.val.done ρ j).data) :=
    .cons hf.cast (.cons hk (.cons hb (.cons (hr 0) (.cons (hr 1) (.cons hv
      (.cons hu.cast (.cons hk (.cons (Number.nat p ρ) (.cons hn
        (.cons hd (.cons hb (.nil ..))))))))))))
  obtain ⟨t,et⟩ := ht.expressions
  obtain ⟨a,ea⟩ := ha.expressions
  obtain ⟨w,ew⟩ := hw.expressions
  refine ⟨⟨t,a,w,[]⟩,?_⟩
  filter_upwards [et,ea,ew] with u dt da dw
  rw [Quad.map,dt,da,dw]
  rfl

theorem fixed (ρ j m : ℕ) :
    ∃ (q : Part) (B : ℕ), ∀ u : Request, u.X.length = m → ∀ S : List ℝ,
      q.Runs ((u.start ρ).join ⟨[],[],[],S⟩)
        ((u.done ρ j).join ⟨[],[],[],S⟩) B (B+S.length) := by
  obtain ⟨q,B,h⟩ := transaction_part (fun u : Fixed m => u.val.start ρ)
    (fun u => u.val.done ρ j) 20 (3*m)
    (fun u => ⟨rfl,by rw [Request.start,flatten_length,u.property],rfl,rfl⟩)
    (fun p => output p j)
  exact ⟨q,B,fun u hu => h ⟨u,hu⟩⟩

theorem plotter (ρ j N : ℕ) :
    ∃ (q : Part) (B : ℕ), ∀ u : Request, u.X.length ≤ N → ∀ S : List ℝ,
      q.Runs ((u.start ρ).join ⟨[],[],[],S⟩)
        ((u.done ρ j).join ⟨[],[],[],S⟩) B (B+S.length) := by
  refine dispatch (Request.start ρ) (Request.done ρ j) N (fun u => u.X.length)
    (fun u => (u.k:ℝ)::Dfs.saved ρ u.n u.c u.d u.b u.r)
    (fun _ => rfl) ?_ (fun m _ => fixed ρ j m)
  intro u
  simp only [Quad.size,Request.start,flatten_length,List.length_cons,Dfs.saved,
    Dfs.ans,List.length_append,List.length_ofFn,List.length_nil]
  omega

end
end Lumii.PlaneCut.Ram.Local

namespace Lumii.PlaneCut.Ram.Dfs
noncomputable section
open Stopped Rewrite

theorem plots : ∃ q B, Plots program q B := by
  obtain ⟨q,B,h⟩ := Local.plotter program.param.ρ program.param.j (2^rootExponent program)
  refine ⟨q,B,?_⟩
  intro X _ hx _ k n c d b r S
  have hr := h ⟨X,k,n,c,d,b,r⟩ hx S
  simp only [Local.Request.start,Local.Request.done,Quad.join,List.append_nil,List.nil_append] at hr
  exact hr

end
end Lumii.PlaneCut.Ram.Dfs
