import Q5Bounds.Q5.Lower.Frontend.ForcingGraphEarlyDomain
import Q5Bounds.Q5.Lower.Frontend.ForcingGraphEarlyFixed

/-! # The first section is pointwise fixed in the four-name context -/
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
open private Stored.guardedForall Stored.readAll Stored.fresh Stored.readImp
  from Q5Bounds.Q5.Lower.Frontend.ForcingGraphFunction

open Compose (rConj rIff)
open private Local.Owner.renameGuard from Q5Bounds.Q5.Lower.Frontend.CodeOwnerNames

open Stored
open Compose (atRaw)

open private Stored.grow from Q5Bounds.Q5.Lower.Frontend.ForcingGraphEdgeBackRow

private theorem keepFixed {g : C F} {v : Form (.raw :: F)} (s : D Γ (fixes g c) d) :
    D (v :: liftHyps .raw Γ) (fixes (up g) (up c)) (d+2) := by
  have d' := (s.lift .raw).weaken v
  rw [fixes,weaken_forall] at d'
  exact d'

abbrev fixedActor : C env := up (up (up classKey))
theorem fixedActions : Lowering scope fixedActor R E 4 :=
  (((loweringOpened.lift.weaken first).lift).weaken second)

theorem firstFixed : D scope (fixedLaw E L) 50500 := by
  have init : D context (fixes (.there .here) initialP) 120 :=
    initialFacts.left.right.right.enlarge (by decide +kernel) (by decide)
  have fx : D scope (fixes fixedActor p) 300 := by
    exact (keepFixed (keepFixed (keepFixed (keepFixed init)))).enlarge le_rfl (by decide)
  have s : D scope (sectionAt L p) 300 :=
    firstHere.right.enlarge (of_decide_eq_true rfl) (by decide)
  exact fixSection fixedActions (by decide) fx s litL

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early
end
