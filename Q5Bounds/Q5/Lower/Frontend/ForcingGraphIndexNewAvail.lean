import Q5Bounds.Q5.Lower.Frontend.ForcingGraphIndexOrderOpen
import Q5Bounds.Q5.Lower.Frontend.ForcingGraphIndexNewTotal

/-! # Opening the two rank computations before introducing their witnesses -/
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

open Source.Forcing.Realize (goodHead)
open GraphKit (depth_rename depth_and depth_ex)
open GraphKit.Orders (carrierF edgeF setF)
open Q5Bounds.Theory (ordinalFormula)
open Order.Compose (level)
open ForcedFinish.Link.Accept.Natural (shift)
open Hierarchy.FirstHead (table)
open VonNeumannArithmetic (ex)
open private Line.rename_and Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
namespace DC

open private DC.carryClosed from Q5Bounds.Q5.Lower.Frontend.ForcingGraphIndexOrderOpen
open ForcedFinish.Link (quantified)
open private Stored.downNew from Q5Bounds.Q5.Lower.Frontend.ForcingGraphDown

theorem expose {p : Form (.raw :: F)} (r : formulaRank p ≤ 3000)
    (u : D Γ (quantified p) (ceiling-1)) :
    D Γ (((guard top).conj p).existsFreeTop Kind.raw) ceiling := by
  have g : formulaRank (guard (top : Raw (.raw :: F))) = 11 := rfl
  have b : Deduction (p :: guard top :: liftHyps .raw Γ) ((guard top).conj p) 6000 2 := by
    apply ((Deduction.hyp (.there .here)).andI (Deduction.hyp .here)).enlarge _ le_rfl
    simp only [formulaRank,g]; omega
  have rp : formulaRank p + 20 + 8 * 1 ≤ 6000 := by omega
  have rq : formulaRank ((guard top).conj p) + 20 + 8 * 1 ≤ 6000 := by
    rw [formulaRank,g]; omega
  have v := ForcedFinish.Link.moveBlock (Γ:=Γ) (k:=6000) (d:=2) 1 p ((guard top).conj p)
    (by decide) rp rq b
  change Deduction (quantified p :: Γ) (((guard top).conj p).existsFreeTop Kind.raw)
    6000 (2+24*1) at v
  apply (u.cut v).enlarge _ (by decide)
  simp only [quantified,formulaRank_all,formulaRank_ex,formulaRank,g,sortRank,K]
  omega

open Hierarchy.Compute
open private renameId from Q5Bounds.Q5.Lower.Frontend.CodeSetBlock
private theorem atArg (op : Hierarchy.Operation) {Δ : List (HF.Formula 1)}
    (i : Pf Δ (Order.closed 1 (Hierarchy.Compute.total op)) 0) :
    Pf Δ (ex (GraphKit.computation (Hierarchy.relation op))) 2 := by
  rw [Order.closed,Hierarchy.Compute.total,rename,Hierarchy.Compute.predicate,availableMap] at i
  have sz : depth (.all (available op 0) : HF.Formula 1) ≤ 430 := by
    have := availableDepth op (0 : Fin 2)
    rw [depth]
    omega
  have j := (Order.Compose.Hit.mk
    (show Pf Δ (.all (available op 0)) 0 from i) sz).atSlot 0
  have a : Pf Δ (available op 0) 2 := by
    rw [availableMap] at j
    exact j.pf
  rw [available,resultEq,
    show two (0 : Fin 2) (Fin.succ (0 : Fin 1)) = id from
      funext (Fin.cases rfl (Fin.cases rfl fun i => i.elim0)), renameId] at a
  exact a

theorem availableAt (op : Hierarchy.Operation) :
    Pf [Order.closed 1 (Hierarchy.Compute.total op)]
      (ex (GraphKit.computation (Hierarchy.relation op))) 2 :=
  atArg op (get List.mem_cons_self)

abbrev levelTotalType := Hierarchy.Compute.total .level

theorem levelTotal : D scope (ambient levelTotalType Fin.elim0) (ceiling-1000000) :=
  Stored.grow (atRanks (Hierarchy.Compute.atSetup .level))

end DC
end Index
end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early
end
