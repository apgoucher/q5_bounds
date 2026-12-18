import Q5Bounds.Q5.Lower.Frontend.CodeNumeralSetBase
import Q5Bounds.Q5.Lower.Frontend.CodeCoordOrder

/-! # The owner is accessible because each literal member is a guarded name -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Positive.NumeralSet
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open CodeInduction
open Line.Ground (old)
open RawAccessibleNames (guard)
open Proof
open Source.Forcing.Realize.Critical
variable {F G : Ctx} {Γ : Assumptions F}

open private CodeInduction.Quot.fwd from Q5Bounds.Q5.Lower.Frontend.CodeCoordOrder

private theorem atChild :
    Deduction (liftHyps .raw branch)
      ((Local.RankStep.child ForcedFinish.base).imp ((literal .here).existsFreeTop Kind.num))
      100 4 := by
  have a := memberLaw
  unfold members at a
  apply (CodeInduction.Quot.fwd (Local.Owner.opened a)).enlarge
    <;> exact of_decide_eq_true rfl

theorem names : Deduction branch (namesOnly top) 100 12 := by
  apply atChild.allI.enlarge <;> exact of_decide_eq_true rfl

private theorem tokenGuard {Γ' : Assumptions (.num :: F)} (i : Variable F Kind.raw) :
    Deduction (literal i :: Γ') (guard (.fvar (.there i))) 100 8 := by
  have a : Deduction (literal i :: Γ') (literal i) 0 0 := .hyp .here
  let z : Raw (.num :: F) := .fvar (.there i)
  have r : Deduction (literal i :: Γ') (.equal z z) 0 0 := ⟨Proof.eqRefl _,le_rfl,le_rfl⟩
  have s := a.right.eqSubstBound (.equal (.bvar .here) (.fvar (.there i))) r
  have t : Deduction (literal i :: Γ') (.equal (name .here) z) 32 4 :=
    s.enlarge (of_decide_eq_true rfl) (by decide)
  apply (t.eqSubstBound (guard (top : Raw (.raw :: .num :: F))).abstractFreeTop
    a.left).enlarge <;> exact of_decide_eq_true rfl

theorem accessible : Deduction branch (guard top) 100 33 := by
  apply Local.RankStep.guardI
  let m := Local.RankStep.child ForcedFinish.base
  have a := (atChild.weaken m).mp (.hyp .here)
  have t := Deduction.exE (q:=guard top) (b:=literal .here) a (tokenGuard .here)
  apply t.intro.allI.enlarge <;> exact of_decide_eq_true rfl

end Q5Bounds.Frontend.SetProof.Positive.NumeralSet
end
