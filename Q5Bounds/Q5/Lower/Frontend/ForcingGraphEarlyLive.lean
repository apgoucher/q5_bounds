import Q5Bounds.Q5.Lower.Frontend.ForcingGraphEarly

/-! # Both newly chosen levels are hereditary
A literal member of either owner satisfies the guard by its membership
law. Accessibility introduction yields the guard for the owner itself. -/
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

theorem rSection {G : Ctx} (ρ : VariableRenaming F G) (a c : Idx F) :
    (sectionAt a c).renameFree ρ = sectionAt (ρ a) (ρ c) := by
  rw [sectionAt,rename_forall,rIff,rConj,Local.Owner.renameGuard]
  rfl

theorem rLocated {G : Ctx} (ρ : VariableRenaming F G) (a c t : Idx F) :
    (located a c t).renameFree ρ = located (ρ a) (ρ c) (ρ t) := by
  rw [located,rConj,rSection]
  rfl

theorem firstHere : D scope (located L p r) 4 := by
  have a : Deduction middle first 0 0 := .hyp .here
  have d := (a.lift .raw).weaken second
  rw [Compose.weaken,first,rLocated] at d
  exact d.enlarge (by decide) (by decide)

theorem secondHere : D scope (located W w r) 4 :=
  (show Deduction scope second 0 0 from .hyp .here).enlarge (by decide) (by decide)

open private fwd from Q5Bounds.Q5.Lower.Frontend.CodeCoordOrder

private theorem hereditaryOwner {Δ : Assumptions F} (c t : Idx (.raw :: F)) :
    Deduction (located .here c t :: liftHyps .raw Δ) (guard top) 100 33 := by
  let Γ := located .here c t :: liftHyps .raw Δ
  have raw : Deduction Γ (located .here c t) 0 0 := .hyp .here
  apply Local.RankStep.guardI
  let X := Local.RankStep.child F
  have member : Deduction (X :: liftHyps .raw Γ)
      ((lower .here (up c)).conj (guard top)) 100 10 := by
    have s := fwd ((Local.Owner.opened raw.right).weaken X)
    apply (s.mp (.hyp .here)).enlarge _ (by decide)
    have low (x y : Idx (Kind.raw :: Kind.raw :: F)) : formulaRank (lower x y) = 0 := rfl
    have low₀ : formulaRank (lower (.here : Idx (Kind.raw :: F)) t) = 0 := rfl
    simp only [sectionAt,formulaRank_all,formulaRank,guardRank,Graph.litRank,low,low₀]; decide
  apply member.right.intro.allI.enlarge _ (by decide)
  have low : formulaRank (lower (.here : Idx (Kind.raw :: Kind.raw :: F)) (up c)) = 0 := rfl
  have price : formulaRank X = 0 := rfl
  simp only [formulaRank,guardRank,low,price]; decide

theorem liveW : H scope W 200 :=
  (hereditaryOwner (Δ:=middle) w r).enlarge (by decide) (by decide)

theorem liveL : H scope L 200 := by
  have x : Deduction middle (guard top) 100 33 := hereditaryOwner _ _
  apply ((x.lift .raw).weaken second).enlarge <;> decide +kernel

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early
end
