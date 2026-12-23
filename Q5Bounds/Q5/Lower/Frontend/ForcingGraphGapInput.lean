import Q5Bounds.Q5.Lower.Frontend.ForcingGraphGapTests
import Q5Bounds.Q5.Lower.Frontend.ForcingGraphDoubleRaw

/-! # Inputs to the two reflections in an arbitrary scope -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open Source.Forcing.Realize.Critical
open CodeInduction CodeInduction.Quot
open RawAccessibleNames (guard)
open Proof
open RawUnion (Idx)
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
  {E W R κ l L : Idx F}
open private Stored.guardedForall Stored.readAll Stored.fresh Stored.readImp
  from Q5Bounds.Q5.Lower.Frontend.ForcingGraphFunction

def totalLaw (E R : Idx F) :=
  Stored.guardedForall ((mem .here (up R)).imp (imageOf (up E) .here))

def coveredLaw (E R : Idx F) :=
  Stored.guardedForall ((imageOf (up E) .here).imp (mem .here (up R)))

def boundLaw (W l : Idx F) := Stored.guardedForall
  ((mem .here (up W)).imp ((atGraph .here dcStage).imp (mem .here (up l))))

def fixedLaw (E L : Idx F) :=
  Stored.guardedForall ((mem .here (up L)).imp (J (up E) .here .here))

def levelLaw (L κ : Idx F) := ambient levelFormula (SetArithmetic.two (nm L) (nm κ))

structure Input (Γ : Assumptions F) (E W R κ l L : Idx F) (d : Nat) : Prop where
  live : ∀ i, H Γ (six E W R κ l L i) d
  domain : D Γ (totalLaw E R) d
  inside : D Γ (coveredLaw E R) d
  cut : D Γ (boundLaw W l) d
  left : D Γ (J E W R) d
  start : D Γ (mem κ W) d
  old : D Γ (mem l R) d
  sendK : D Γ (Stored.J2 E κ l) d
  stageK : D Γ (atGraph κ dcStage) d
  levelK : D Γ (levelLaw L κ) d
  fixed : D Γ (fixedLaw E L) d
  large : D Γ (atGraph κ aboveOmega) d

structure Laws (Γ : Assumptions F) (E : Idx F) (d : Nat) : Prop where
  lower : D Γ (atGraph E GraphKit.Premise.downward) d
  send : D Γ (atGraph E (Clause.move dcStage).law) d
  pass : D Γ (atGraph E (Clause.move (boundedStage dcStage)).law) d
  reflect : D Γ (atGraph E (Clause.reflect (stageAbove dcStage)).law) d
  relate : D Γ (atGraph E (Clause.move (.mem 0 1 : HF.Formula 2)).law) d

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap
end
