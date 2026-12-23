import Q5Bounds.Q5.Lower.Frontend.ForcingGraphIndexTable
import Q5Bounds.Q5.Lower.Frontend.ForcingGraphGapHead

/-! The head at the first rank suffices. The common graph supplies the
cofinal family of heads without a recursion through smaller forcings. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open Source.Forcing.Realize.Critical
open CodeInduction CodeInduction.Quot
open RawAccessibleNames (guard)
open Proof
open RawUnion (Idx lower)
open Uniform (inputScope)
open Graph (C up)
open GraphKit (ambient depth Clause levelFormula stageAbove boundedStage)
open ForcedFinish.Link.Accept.Natural (ambientCost)
open ForcedFinish.Link (both)
open VonNeumannArithmetic (entry andF)
open Force (K)
open Stored (H D J imageOf six)
open GraphKit.Premise (aboveOmega)
open RawCollect (guardRank)
open Source.Forcing.Realize (dcStage)
variable {F : Ctx} {Γ : Assumptions F} {d h k n : Nat}
  {a c t : Idx F}

open private Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
namespace Index
open GraphKit (rankFormula)
open SetArithmetic (two)
open private Stored.guardedForall from Q5Bounds.Q5.Lower.Frontend.ForcingGraphFunction
open private Stored.grow from Q5Bounds.Q5.Lower.Frontend.ForcingGraphEdgeBackRow
variable {G : Ctx} {x y u v e b : Idx F}

open private Stored.readAll Stored.readImp from Q5Bounds.Q5.Lower.Frontend.ForcingGraphFunction
open private Stored.readMember Stored.readExists from Q5Bounds.Q5.Lower.Frontend.ForcingGraphDown
open Measure.Pinned (binary registered)
open SetArithmetic (rename)
open Force (Pf get)

open Source.Forcing.Realize (goodHead cofinalHeads)
open GraphKit (depth_rename depth_and)
open private Line.rename_and from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

structure First : Prop where
  orders : D scope (atGraph kappa GraphKit.Orders.both) ceiling
  head : D scope (atGraph kappa goodHead) (ceiling+1024)
  smaller : D scope (mem kappa lambda) ceiling
  fixedBelow : D scope (fixedLaw (arrive E) kappa) ceiling

private def starter : List (HF.Formula 3) :=
  [fixedOn 0 1, .mem 1 2, VonNeumannArithmetic.twoStep 0 1 2, rename (fun _ => 1) goodHead,
    registered 0 (.move (boundedStage goodHead)), rename (fun _ => 1) GraphKit.Orders.both]

private def parameters : Fin 3 → Idx frame := SetArithmetic.three (arrive E) kappa lambda

private theorem cofinalCost : depth cofinalHeads ≤ 750 := by
  have b := stageTight
  rw [dcStage,depth_and,depth_and] at b
  omega

private theorem packStage : Pf starter (rename (fun _ => 1) dcStage) 1250 := by
  have h : Pf starter (rename (fun _ => 1) goodHead) 0 := (get (.tail _ (.tail _ (.tail _ (.head _)))))
  have c : Pf starter (rename (fun _ => 1) cofinalHeads) 1100 := by
    have a : Pf starter (VonNeumannArithmetic.twoStep 0 1 2) 0 :=
      get (.tail _ (.tail _ (.head _)))
    have u : Pf starter (fixedOn 0 1) 0 := get (.head _)
    have b : Pf starter (.mem 1 2) 0 := get (.tail _ (.head _))
    have l : Pf starter (registered 0 (.move (boundedStage goodHead))) 0 :=
      get (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    apply Force.pad (openStep a (p:=rename (fun _ => 1) cofinalHeads)
      (h:=1000) (by rw [depth_rename]; exact cofinalCost) ?_) (by decide)
    intro m Δ f e y left right
    have head := Force.carry e h
    rw [Line.rename_comp] at head ⊢
    exact cofinalDouble (k:=f 1) (E:=f 0) (l:=f 2) (Force.carry e u) (Force.carry e b)
      left right head (renLaw _ e l)
  have o : Pf starter (rename (fun _ => 1) GraphKit.Orders.both) 0 := (get (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
  have b := stageTight
  rw [dcStage,depth_and,depth_and] at b
  rw [dcStage,Line.rename_and,Line.rename_and]
  exact Force.pad (o.andI (h.andI c (capGap (by simp only [depth_and,depth_rename]; omega)))
    (capGap (by simp only [depth_and,depth_rename]; omega))) (by decide)

private theorem firstSupply (t : First) (v : Boundary) :
    Stored.S scope parameters starter (ceiling+2000) := by
  have h : ∀ i, H scope (parameters i) (ceiling+2000) :=
    Fin.cases (Stored.grow prior.graph) (Fin.cases (Stored.grow hK)
      (Fin.cases (Stored.grow hT) fun i => i.elim0))
  refine ⟨h,?_⟩
  intro p hp
  rw [Line.read_ambient]
  simp only [starter,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl
  · rw [fixedOn,Stored.readAll,Stored.readImp,Stored.readMember,Stored.readEntry]
    exact Stored.grow t.fixedBelow
  · exact Stored.grow t.smaller
  · rw [Stored.readStep]; exact v.edge
  · rw [Local.ambientRename]; exact Stored.grow t.head
  · rw [registered,Local.ambientRename]; exact Stored.grow (saved headMovement)
  · rw [Local.ambientRename]; exact Stored.grow t.orders

theorem stageAt (t : First) (v : Boundary) :
    D scope (atGraph kappa dcStage) (ceiling+5000) := by
  have z := packStage.transport le_rfl (firstSupply t v)
  rw [Line.read_ambient,Local.ambientRename] at z
  exact Stored.grow z

structure Remaining : Prop extends First where
  existsRank : Existence
  unique : Unique
  cut : D scope (boundLaw (arrive W) lambda) ceiling
  level : D scope (levelLaw (arrive L) kappa) ceiling
  infinity : D scope (atGraph kappa aboveOmega) ceiling

theorem ranks (r : Remaining) : Ranks := by
  have v := boundary r.unique
  exact statement r.existsRank v ⟨r.cut,stageAt r.toFirst v,r.level,r.infinity⟩

end Index
end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early
end
