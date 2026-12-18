import Q5Bounds.Q5.Lower.Frontend.CodeNumeralSuccBase
import Q5Bounds.Q5.Lower.Frontend.CodeNumeralSuccOffer
import Q5Bounds.Q5.Lower.Frontend.CodeNumeralSetGuard

/-! # Opening a guarded representative of an arbitrary quotient member -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Positive.NumeralSet
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open CodeInduction
open Line.Ground (old)
open RawAccessibleNames (guard)
open RawMemberRepresentative (quotientMember)
open RawEventualHeredity (nameEquality)
open RawEventualStage (numeralLaw)
open SetArithmetic (two)
open Proof
variable {F G : Ctx} {Γ : Assumptions F}

open ForcedFinish.Link.Accept
open private Numeric.shift from Q5Bounds.Q5.Lower.Frontend.CodeAll
open private Positive.shiftNames from Q5Bounds.Q5.Lower.Frontend.CodePositiveOmega
open private Positive.tokenRank from Q5Bounds.Q5.Lower.Frontend.CodePositiveNames

abbrev Owner := Kind.raw :: ForcedFinish.base
abbrev Argument := Kind.raw :: Owner
abbrev StepScope := Kind.num :: Argument
abbrev w : Variable Argument Kind.raw := .there .here
abbrev arg : Variable Argument Kind.raw := .here

def localStep := premise branch top
def openToken := token arg :: liftHyps .num localStep
def withGuard := guard (name (F:=StepScope) .here) :: openToken

private theorem represented : Deduction localStep (represents arg) 1024 550 := by
  let m := quotientMember top (.fvar w)
  have n := names.lift .raw
  rw [show (namesOnly (top : Raw Owner)).weakenFree Kind.raw = namesOnly (.fvar w)
    from Positive.shiftNames .here] at n
  have k : Deduction localStep (namesOnly (.fvar w)) 100 15 :=
    (n.weaken (guard top)).weaken m
  apply (k.cut (memberRep arg (.fvar w) .here (.there .here))).enlarge
  · have rn := namesRank (.fvar w)
    have rr := repRank arg
    rw [formulaRank]
    omega
  · decide

private theorem evidence : Deduction openToken (token arg) 0 0 := .hyp .here

theorem previous : Deduction withGuard
    (nameEquality (.fvar (.there arg)) (name .here)) 1024 16 := by
  have h := evidence
  unfold token at h
  apply (h.right.weaken (guard (name .here))).enlarge
  · have r := Rep.erank (.fvar (.there arg)) (name (F:=StepScope) .here)
    simp only [formulaRank,rank_guard]; omega
  · decide

def priorGuard : Ref withGuard (guard (.fvar (.there arg))) :=
  .there (.there (Numeric.shift .num (.there .here)))

def arithmetic : Ref withGuard (numeralLaw StepScope) := by
  let N : Ref branch (numeralLaw _) := .there (Numeric.shift .raw ForcedFinish.Link.Accept.law)
  let B : Ref localStep (numeralLaw _) := .there (.there (Numeric.shift .raw N))
  exact .there (.there (Numeric.shift .num B))

def retained : Ref withGuard (members (.fvar (.there w))) := by
  let a : Ref branch (members top) := .here
  have p : Ref localStep (members (.fvar w)) := by
    have v := Numeric.shift .raw a
    rw [show (members (top : Raw Owner)).weakenFree Kind.raw = members (.fvar w)
      from renameMembers (VariableRenaming.weaken Kind.raw) .here] at v
    exact .there (.there v)
  have v := Numeric.shift .num p
  rw [show (members (.fvar w)).weakenFree Kind.num = members (.fvar (.there w))
    from renameMembers (VariableRenaming.weaken Kind.num) w] at v
  exact .there (.there v)

theorem nextGuard : Deduction withGuard (guard (nu (Root.succ (number .here)))) 512 512 :=
  (Calibrate.guard_succ .here arithmetic .here).enlarge (by decide) (by decide)

theorem nextLiteral :
    Deduction withGuard (member (nu (Root.succ (number .here))) (.fvar (.there w))) 1024 520 :=
  memberOfName _ _ retained nextGuard

theorem nextShape : Deduction withGuard
    (Line.read (VonNeumannArithmetic.successor 0 1)
      (two (name .here) (nu (Root.succ (number .here))))) 8192 8192 :=
  successorNumeral .here arithmetic (by decide)

theorem viaRepresentative (h : Deduction withGuard
    (successorWitness (.fvar (.there arg)) (.fvar (.there w))) (2^221) (2^221)) :
    Deduction branch (Natural.closed top) (2^250) (2^250) := by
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
  apply finish
  have d := Deduction.exE (b:=token arg) (q:=successorWitness (.fvar arg) (.fvar w)) represented k
  apply d.enlarge
  · have t := Positive.tokenRank arg
    have v := successorWitnessRank (.fvar arg) (.fvar w)
    omega
  · decide

end Q5Bounds.Frontend.SetProof.Positive.NumeralSet
end
