import Q5Bounds.Q5.Lower.Frontend.ForcingGraphIndexNew
import Q5Bounds.Q5.Lower.Frontend.ForcingGraphIndexBound
import Q5Bounds.Q5.Lower.Frontend.ForcingGraphOrdinalFinish
import Q5Bounds.Q5.Lower.Frontend.ForcingGraphIndexSmaller
import Q5Bounds.Q5.Lower.Frontend.ForcingGraphIndexUnique
import Q5Bounds.Q5.Lower.Frontend.CodeComposeRankInclude
import Q5Bounds.Q5.Lower.Frontend.ForcingGraphIndexCover
import Q5Bounds.Q5.Lower.Frontend.ForcingGraphIndexChecks

/-! # Remaining rank and first-stage deductions

The first rank is a subset of its level L. Transfer the fixedness law
for L to the first rank. This uses one instance of ordinary induction,
which is supplied by the existing hierarchy frontend. -/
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

open private Index.keepFixed from Q5Bounds.Q5.Lower.Frontend.ForcingGraphIndexScope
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

namespace DC
open Order.Compose (Hit Goal done sub level renSub small levelDepth)
open Order.Compose.Envelope (holdDepth holds renHolds)
open Line.Ground (inductionF)
open Hierarchy.FirstHead (locate bad)
open GraphKit.Orders (carrierF edgeF)
open ForcedFinish.Link.Accept.Natural (shift)
open VonNeumannArithmetic (ex)
open Source.Forcing.Realize.Critical (container)

private def statements : List (HF.Formula 3) :=
  [Order.closed 3 (inductionF Order.Compose.Envelope.Q),level 1 2,fixedOn 0 2]

private theorem derive : Pf statements (fixedOn 0 1) 256 := by
  have m := Order.Compose.Envelope.general (Γ:=statements) (.head _)
  have u : Hit statements (.all (holds 0)) 199 :=
    ⟨m,by rw [depth]; have := holdDepth (0 : Fin 4); omega⟩
  have t := u.atSlot 1
  rw [renHolds] at t
  have a : Pf statements (level 1 2) 72 := get (.tail _ (.head _))
  have l : Pf statements (sub 1 2) 204 := Order.Compose.Envelope.use t a
  have f : Pf statements (fixedOn 0 2) 0 := get (.tail _ (.tail _ (.head _)))
  let p := HF.Formula.mem (0 : Fin 4) 2
  have j := (Hit.mk l (of_decide_eq_true rfl)).push p
  rw [renSub] at j
  have z := (j.atSlot 0).ap (e:=0) (get List.mem_cons_self)
  have y : Hit statements (fixedOn 0 2) 0 := ⟨f,by decide⟩
  have b : Hit (p :: statements.map (rename Fin.succ)) (fixedOn 1 3) 0 := y.push p
  have r := (b.atSlot 0).ap z.pf
  have g : Order.Compose.Goal statements (fixedOn 0 1) 214 := (Order.Compose.done r.pf).imp.all
  exact Force.pad (g (by decide)) (by decide)

abbrev LevelAt : Prop := D scope (levelLaw (arrive L) kappa) (ceiling-1000)

private def sites : Fin 3 → Idx frame := SetArithmetic.three (arrive E) kappa (arrive L)
private theorem proofInputs (l : LevelAt) : Stored.S scope sites statements (ceiling-1000) := by
  have hk : H scope kappa 12 :=
    (((readRank (P:=Third.scope) (up L)).1).lift .raw).weaken (ranked (up Third.Y))
  have hl : H scope (arrive L) 206 :=
    (((((liveL.lift .raw).weaken Third.law).lift .raw).weaken (ranked (up L))).lift .raw
      |>.weaken (ranked (up Third.Y)))
  have f : D scope (fixedLaw (arrive E) (arrive L)) 50506 :=
    Index.keepFixed (Index.keepFixed (Index.keepFixed firstFixed))
  have live : ∀ i, H scope (sites i) (ceiling-1000) :=
    Fin.cases (Stored.grow prior.graph) (Fin.cases (Stored.grow hk)
      (Fin.cases (Stored.grow hl) fun i => i.elim0))
  refine ⟨live,?_⟩
  intro p hp
  rw [Line.read_ambient]
  simp only [statements,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl
  · rw [Order.closed,Local.ambientRename,
      show (nm ∘ sites) ∘ (Fin.elim0 : Fin 0 → Fin 3) = Fin.elim0 from funext fun i => i.elim0]
    have h := Hierarchy.inductionGround Order.Compose.Envelope.Q
      ((holdDepth _).trans (by decide))
    exact Stored.grow (atRanks (h.enlarge (by decide) le_rfl))
  · rw [level,Local.ambientRename,SetArithmetic.two_map]; exact l
  · rw [fixedOn,Stored.readAll,Stored.readImp,Stored.readMember,Stored.readEntry]
    exact Stored.grow f

theorem fixedOfLevel (l : LevelAt) :
    D scope (fixedLaw (arrive E) kappa) ceiling := by
  have v := derive.transport le_rfl (proofInputs l)
  rw [Line.read_ambient,fixedOn,Stored.readAll,Stored.readImp,Stored.readMember,Stored.readEntry] at v
  exact Stored.grow v

/-- Compare the outputs of two computations at each child, then apply
extensionality and ground induction. No rank existence premise is needed. -/
theorem rankUnique : Tight := tightOf Order.Compose.Rho.inclusion

theorem strictGrowth : D scope (mem kappa lambda) ceiling := smaller rankUnique

end DC
end Index
end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early
end
