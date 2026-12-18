import Q5Bounds.Q5.Lower.Frontend.CodeSetDeductions
import Q5Bounds.Q5.Lower.Frontend.CodeInputCongruence
import Q5Bounds.Q5.Lower.Frontend.CodeOrderDecode
import Q5Bounds.Q5.Lower.Frontend.CodeFoundationEquality

/-! # Reusing one paid input and one forcing site in all three deductions -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof
open Q5Bounds.Q5.Lower
open LaverWA0
open CodeInduction
open Force (Pf T valid progressSite)
open Atoms.EqLogic (eqAt)
variable {Ω : List (HF.Formula 1)}

/-- Extend a list of priced deductions by the five laws with closed input proofs. -/
def inputTheory (Ω : List (HF.Formula 1)) : List (HF.Formula 1) :=
  withEquality (closedAtInput (PureZFCore.sentence .pairing) :: Ω)

theorem Background.input (h : Background Ω) : Background (inputTheory Ω) :=
  (h.consClosed pairingAtSetup (by decide) (by decide)).withEquality

theorem inputEquality (Ω : List (HF.Formula 1)) : Order.Equality (inputTheory Ω) :=
  equalityAtInput _

theorem inputPairing (Ω : List (HF.Formula 1)) :
    closedAtInput (PureZFCore.sentence .pairing) ∈ inputTheory Ω :=
  .tail _ (.tail _ (.tail _ (.tail _ (.head _))))

theorem inputKept {u : HF.Formula 1} (h : u ∈ Ω) : u ∈ inputTheory Ω :=
  .tail _ (.tail _ (.tail _ (.tail _ (.tail _ h))))

abbrev atSite (Ω : List (HF.Formula 1)) := Prepare.site :: raised Ω

open private Atoms.extension from Q5Bounds.Q5.Lower.Frontend.CodeSetAtoms

/-- The four fresh slots can all be filled with the same term when
only the order site needs to survive. -/
theorem orderAtSite
    (r : Pf (Atoms.context Ω) Atoms.reflexivity (2^238))
    (t : Pf (Atoms.context Ω) Atoms.transitivity (2^238)) :
    Force.Preorder (atSite Ω) progressSite :=
  (Force.order r t).map (Atoms.extension (Ω:=Ω) (Δ:=atSite Ω) (Atoms.EqLogic.keep fun _ i => i) 0 0 0 0)

/-- The additional equality inputs refer to the four fresh slots at
which the existing atomic forcing laws are stated. -/
structure EquationInputs (Ω : List (HF.Formula 1)) : Prop where
  refl : Pf (Atoms.context Ω) ((valid Atoms.site 0).imp (eqAt Atoms.site 0 2 2)) T
  trans : Pf (Atoms.context Ω) ((valid Atoms.site 0).imp ((eqAt Atoms.site 0 1 2).imp
    ((eqAt Atoms.site 0 2 3).imp (eqAt Atoms.site 0 1 3)))) T

structure SiteInfo (Ω : List (HF.Formula 1)) : Prop where
  order : Force.Preorder (atSite Ω) progressSite
  data : Foundation.Data (atSite Ω) progressSite

theorem siteFromInputs (c : Order.Composition (inputTheory Ω))
    (e : Atoms.EqLaw (inputTheory Ω)) (u : EquationInputs (inputTheory Ω)) :
    SiteInfo (inputTheory Ω) := by
  have p := inputPairing Ω
  have r := Order.refl p
  have t := Order.trans p (Order.rules (inputEquality Ω) c)
  have a := Atoms.ofFixedEquation r t e
  exact ⟨orderAtSite r t, Foundation.Data.ofFixed a.laws e u.refl u.trans⟩

end Q5Bounds.Frontend.SetProof
end
