import Q5Bounds.Q5.Lower.Frontend.ForcingGraphEarlyLive

/-! # Reflected owners for p and w
Start with an owner of the literal level at either cutoff. The reflection
test at r gives another representative with the same law below r. -/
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

open private Q5Bounds.Frontend.Sets.rename_exists from Q5Bounds.Frontend.Sets
open private Local.substAll from Q5Bounds.Q5.Lower.Frontend.CodeLocalPattern
open GraphKit
open Local (owner ownership)

private theorem ownerEq (c : Idx inputScope) :
    owner (nm c) = sectionAt .here (up c) := by
  erw [owner,pullNext,levelPattern,Local.substAll]
  apply congrArg (Formula.forallFreeTop (σ := language) Kind.raw)
  let t : Actual (.raw :: Two) (.raw :: .raw :: inputScope) :=
    VariableSubstitution.liftFree (σ := language) Kind.raw
      (VariableSubstitution.liftFree Kind.raw (oneArg (nm c)))
  exact congrArg₂ Formula.iff rfl (congrArg₂ Formula.conj rfl (subst_guard top t))

abbrev fresh (c t : Idx F) : Form F :=
  (located .here (up c) (up t)).existsFreeTop Kind.raw

private theorem birth (c : Idx inputScope)
    (h : Deduction context (below (nm c) cutoff) 5961 116) :
    D context (fresh c initialR) 160 := by
  have any : Deduction context (ownership (nm c)) 5961 144 := by
    rw [ownership,ownerEq]
    exact Local.GraphDomain.Section.domain c
  have d := (Local.reflectOwner h).mp any
  rw [ownerEq] at d
  exact d.enlarge (by decide) (by decide)

private theorem keep {v : Form (.raw :: F)} (s : D Γ (fresh c t) d) :
    D (v :: liftHyps .raw Γ) (fresh (up c) (up t)) (d+2) := by
  have d' := (s.lift .raw).weaken v
  rw [Compose.weaken,fresh,Q5Bounds.Frontend.Sets.rename_exists,rLocated] at d'
  exact d'

theorem birthL : D opened (first.existsFreeTop Kind.raw) 200 := by
  exact (keep (v:=roster classKey .here) (keep (v:=Local.GraphDomain.packet)
    (birth initialP Local.startBelow))).enlarge le_rfl (by decide : 164 ≤ 200)

theorem birthW : D middle (second.existsFreeTop Kind.raw) 200 := by
  have lo := Local.lowerBelow.enlarge le_rfl (by decide : 115 ≤ 116)
  exact (keep (v:=first) (keep (v:=roster classKey .here) (keep (v:=Local.GraphDomain.packet)
    (birth initialW lo)))).enlarge le_rfl (by decide : 166 ≤ 200)

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early
end
