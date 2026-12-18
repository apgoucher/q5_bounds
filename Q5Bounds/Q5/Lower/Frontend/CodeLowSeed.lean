import Q5Bounds.Q5.Lower.Frontend.CodeNumberSetup

/-! # An inductive set at the arithmetic proof rank

Open the literal numeral owner once. For closure, replace an arbitrary
member by its numerical representative and use the successor numeral as
witness. The three final introductions and the eliminations of the two
existentials fit below height 2^224 when we keep the bounds from
`provide`. The name condition in the stronger omega witness is unnecessary.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open CodeInduction
open Line.Ground (old)
open RawAccessibleNames (guard)
open RawMemberRepresentative (quotientMember)
open Proof
open Line (read)
open private Line.Ground.shiftRead from Q5Bounds.Q5.Lower.Frontend.CodeSearchOrder
open private Line.Ground.readAll from Q5Bounds.Q5.Lower.Frontend.CodeForceImpIntro
open private Line.read_imp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private LaverWA0.VonNeumannArithmetic.inductiveSet from Q5Bounds.Theory.VonNeumannArithmetic

namespace Positive.NumeralSet
open ForcedFinish.Link.Accept
open private Positive.tokenRank from Q5Bounds.Q5.Lower.Frontend.CodePositiveNames
open private represented evidence from Q5Bounds.Q5.Lower.Frontend.CodeNumeralSuccRep
open private pairsAtStep from Q5Bounds.Q5.Lower.Frontend.CodeNumeralSucc
variable {F : Ctx} {Γ : Assumptions F}

private theorem finishLow (w : Raw F)
    (h : Deduction (premise Γ w) (successorWitness top (old w)) (2^223) (2^223)) :
    Deduction Γ (Natural.closed w) (2^224) (2^223+3) := by
  have form : Natural.closed w =
      (((guard top).imp ((quotientMember top (old w)).imp
        (successorWitness top (old w)))).forallFreeTop Kind.raw) := by
    rw [Natural.closed,← Line.read_ambient,Natural.closedF,Line.Ground.readAll,Line.read_imp]
    apply congrArg (Formula.forallFreeTop (σ:=language) Kind.raw)
    apply congrArg (Formula.imp (guard top))
    refine congrArg₂ Formula.imp ?_ ?_
    · rw [Line.read_ambient]
      rfl
    · exact congrArg (read successorWitnessF) (funext <| Fin.cases rfl
        (Fin.cases rfl (fun i => i.elim0)))
  rw [form]
  unfold premise at h
  apply h.intro.intro.allI.enlarge
  · have a := Rep.qrank top (old w)
    have b := successorWitnessRank top (old w)
    simp only [formulaRank,rank_guard]
    omega
  · decide

private theorem viaLow (h : Deduction withGuard
    (successorWitness (.fvar (.there arg)) (.fvar (.there w))) (2^221) (2^221)) :
    Deduction branch (Natural.closed top) (2^224) (2^223+3) := by
  have a := evidence
  unfold token at a
  have k : Deduction openToken
      ((successorWitness (.fvar arg) (.fvar w)).weakenFree Kind.num) (2^222) (2^222) := by
    rw [shiftWitness]
    apply (a.left.cut h).enlarge
    · have r := Rep.erank (.fvar (.there arg)) (name (F:=StepScope) .here)
      have z := successorWitnessRank (.fvar (.there arg) : Raw StepScope) (.fvar (.there w))
      simp only [formulaRank,rank_guard]
      omega
    · decide
  apply finishLow
  have d := Deduction.exE (b:=token arg) (q:=successorWitness (.fvar arg) (.fvar w)) represented k
  apply d.enlarge
  · have t := Positive.tokenRank arg
    have v := successorWitnessRank (.fvar arg) (.fvar w)
    omega
  · decide

private theorem stepLow :
    Deduction branch (ForcedFinish.Link.Accept.Natural.closed top) (2^224) (2^223+3) := by
  have m := quotient (Γ:=withGuard) (pairsAtStep.enlarge le_rfl (by decide))
    (by decide) (by decide) nextLiteral
  have s := replaceNumeral (Γ:=withGuard) .here (.there arg) (by decide) (by decide) pairsAtStep
    arithmetic .here priorGuard previous nextShape
  exact viaLow (provide nextGuard s m)

private theorem closedLow : Deduction branch (Positive.closed top) (2^224) (2^223+7) := by
  have step : Deduction branch (read Natural.closedF (fun _ => top))
      (2^224) (2^223+3) := by
    rw [Line.read_ambient]
    exact stepLow
  exact Line.CheckChild.pairI (by decide +kernel)
    (zero.enlarge (by decide : 32768 ≤ 2^224) le_rfl) step

private theorem lowWitness :
    Deduction branch ((read NumberSetup.seed (Fin.elim0 : Fin 0 → Raw ForcedFinish.base)).weakenFree
      Kind.raw) (2^224) (2^223+12) := by
  rw [Line.Ground.shiftRead,
    show old ∘ (Fin.elim0 : Fin 0 → Raw ForcedFinish.base) = Fin.elim0
      from funext (fun i => i.elim0)]
  refine Line.CheckChild.exI (n:=0) (ρ:=Fin.elim0) (p:=LaverWA0.VonNeumannArithmetic.inductiveSet 0)
    (k:=2^224) (d:=33) (e:=2^223+7) (by decide +kernel)
    (accessible.enlarge (by decide) le_rfl) ?_
  rw [show Fin.cases (top : Raw Owner) (Fin.elim0 : Fin 0 → Raw Owner) =
    (fun _ : Fin 1 => top) from funext (Fin.cases rfl fun i => i.elim0)]
  exact closedLow

end Positive.NumeralSet

open Positive.NumeralSet in
theorem NumberSetup.seedSmall :
    Deduction ForcedFinish.start (read NumberSetup.seed Fin.elim0) (2^240) (2^224) := by
  apply (Positive.NumeralSet.atSetup.exE (b:=members top) (q:=read NumberSetup.seed Fin.elim0)
    lowWitness).enlarge _ (by decide)
  have m := membersRank (top : Raw (.raw :: ForcedFinish.base))
  have r : formulaRank (read NumberSetup.seed (Fin.elim0 : Fin 0 → Raw ForcedFinish.base)) ≤ 98 :=
    (Line.read_rank ..).trans (by rw [NumberSetup.seedDepth])
  omega

end Q5Bounds.Frontend.SetProof
end
