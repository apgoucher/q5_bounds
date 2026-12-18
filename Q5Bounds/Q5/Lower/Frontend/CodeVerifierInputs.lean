import Q5Bounds.Q5.Lower.Frontend.CodeVerifierSetup
import Q5Bounds.Q5.Lower.Frontend.CodeVerifierDecision
import Q5Bounds.Q5.Lower.Frontend.CodeForceSubstitution
import Q5Bounds.Q5.Lower.Frontend.CodePreparedForce
import Q5Bounds.Q5.Lower.Frontend.CodeEquationSeparation
import Q5Bounds.Q5.Lower.Frontend.CodeOrderInduction
import Q5Bounds.Q5.Lower.Frontend.CodePreparedReject
import Q5Bounds.Q5.Lower.Frontend.CodeFoundationTransFinish
import Q5Bounds.Q5.Lower.Frontend.CodeFoundationRefl
import Q5Bounds.Q5.Lower.Frontend.CodeRowTests

/-! # Assembling the three deductions from local proofs

All inputs refer to a single common ground theory. Two atomic induction
instances supply the equality laws used for substitution. The third
instance handles the verifier. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof
open Q5Bounds.Q5.Lower
open LaverWA0
open CodeInduction
open Force (Pf T valid progressSite)
variable {Ω : List (HF.Formula 1)} {Ξ : List (HF.Formula 5)}
open Foundation.AtomicInduction

structure InductionInputs (Ω : List (HF.Formula 1)) : Prop where
  diagonal : Pf (Atoms.context Ω) (instanceFor reflexiveTest Atoms.site) (2^243)
  composition : Pf (Atoms.context Ω) (instanceFor transitiveTest Atoms.site) (2^243)
  verifier : Pf (atSite Ω) Foundation.nameInduction Foundation.D

theorem InductionInputs.equations (g : InductionInputs Ω)
    (o : Force.Preorder (Atoms.context Ω) Atoms.site) (e : Atoms.EqLaw Ω) :
    EquationInputs Ω :=
  ⟨reflexivity o e.expand g.diagonal 0 2, transitivity o e.expand g.composition 0 1 2 3⟩

/-- A site satisfying R is chosen once. Every one of the internal
deductions uses the name of the input checked at this very site. -/
def SiteConstruction (Ω : List (HF.Formula 1)) : Prop :=
  ∃ (Δ : List (HF.Formula 1)) (G : HF.Formula 1) (R : HF.Formula 6),
    Prepared.Stages Δ G ∧ GraphKit.depth R ≤ 2^252 ∧
    Pf (Line.acceptable :: Ω) (Prepared.chosen R) (2^253-2048) ∧
    (∀ u ∈ Δ, GraphKit.depth u ≤ 2^246) ∧
    Search.reflectF MatrixEval.reject ∈ Ω ∧
    Pf (Prepared.localAt Ω R) (Force.tr Prepared.location 0 Prepared.checkSlots
      (VonNeumannArithmetic.number (0 : Fin 1))) (2^252) ∧
    ∀ u ∈ Δ, Pf (Prepared.localAt Ω R)
      (Force.tr Prepared.location 0 Prepared.checkSlots u) Force.floorHeight

theorem SiteConstruction.initial (h : SiteConstruction Ω) (a : SiteInfo Ω)
    (decision : Force.DecisionInput Ω) :
    Pf (Line.acceptable :: Ω) Prepared.initial (2^253-1024) := by
  obtain ⟨_,_,_,stages,small,start,bound,negative,live,facts⟩ := h
  have screen := Prepared.screenAt a.order a.data (Force.DecisionInput.expand decision)
    small negative live
  exact stages.initial a.data small start bound screen facts

open Atoms.Equation in
structure GraphInputs (Ω : List (HF.Formula 1)) : Prop where
  instances : Instances Ω
  union : closedAtInput (PureZFCore.sentence .union) ∈ Ω
  filter : closedAtInput separation ∈ Ω

theorem GraphInputs.build (h : GraphInputs (inputTheory Ω)) :
    Atoms.Equation.Construction (inputTheory Ω) :=
  Atoms.Equation.Sets.build ⟨inputEquality Ω,inputPairing Ω,h.union,h.filter⟩ h.instances

theorem GraphInputs.site (h : GraphInputs (inputTheory Ω)) (o : Order.StepComposition (inputTheory Ω))
    (g : InductionInputs (inputTheory Ω))
    (law : closedAtInput Order.Change.law ∈ inputTheory Ω) : SiteInfo (inputTheory Ω) := by
  have p := inputPairing Ω
  have steps := Order.fromOrdinary law o
  have o := Force.order (Order.refl p) (Order.trans p (steps.rules (inputEquality Ω)))
  have e := Atoms.Equation.ofConstruction h.build
  exact verifiedSite steps h.build (g.equations o e)

end Q5Bounds.Frontend.SetProof
end
