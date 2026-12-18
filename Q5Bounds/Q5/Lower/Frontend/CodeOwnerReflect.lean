import Q5Bounds.Q5.Lower.Frontend.CodeLocalPull
import Q5Bounds.Q5.Lower.Frontend.CodeOwnerLogic
import Q5Bounds.Q5.Lower.Frontend.CodeOwnerSpecialise

/-! # The rank reflection test in the scope of a fresh level owner -/
namespace Q5Bounds.Frontend.Source.Forcing.Realize.Critical.Local.Owner
open Q5Bounds.Q5 Q5Bounds.Q5.Lower GraphKit
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Uniform (inputScope)
open Proof

open GraphSetup (names)
open RawAccessibleNames (guard)
open private Q5Bounds.Q5.Lower.GraphKit.ambient_rank from Q5Bounds.Q5.Lower.GraphExistence

open private bundleRank testRank from Q5Bounds.Q5.Lower.Frontend.CodeGraph

private abbrev slot : Ctx := [.raw]
private def arg : Actual slot S := VariableSubstitution.cons top VariableSubstitution.empty
private def insertNum : Actual (.raw :: names) S :=
  VariableSubstitution.of_renaming (VariableRenaming.lift (VariableRenaming.weaken Kind.num))

private theorem one (P : Form (.raw :: names)) {t : Test}
    (h : t ∈ standard requests) (eq : t.statement = P.forallFreeTop Kind.raw) :
    Deduction (liftHyps .raw context) (inst P insertNum)
      5961 110 := by
  have d := test h
  rw [eq,weaken_forall] at d
  have a := opened d
  rw [show (P.renameFree (VariableRenaming.lift (VariableRenaming.weaken Kind.num))) =
    inst P insertNum from (Formula.substituteMapped_of_renaming _ P).symm] at a
  have same : formulaRank (inst P insertNum) = formulaRank P := formulaRank_subst P _
  rw [same] at a
  have bound := testRank bundleRank h
  rw [eq,formulaRank_all] at bound
  exact a.enlarge (max_le le_rfl (bound.trans (by decide))) le_rfl

private theorem liftLaw (P : Form Two) :
    inst (graphLaw (cutAt slot) P (single slot)) insertNum = graphLaw (old cutoff) P arg := by
  change ((existence P (single slot)).substituteFree insertNum).imp
    (inst (bounded (cutAt slot) (pullNext P (single slot))) insertNum) = _
  unfold existence bounded
  rw [inst_subst,subst_exists _ insertNum]
  change (inst (P.existsFreeTop Kind.raw) _).imp
    (((below top (old (old cutoff))).conj
    ((pullNext P (single slot)).substituteFree
      (VariableSubstitution.liftFree Kind.raw insertNum))).existsFreeTop Kind.raw) = _
  unfold pullNext
  rw [inst_subst]
  refine congrArg₂ Formula.imp ?_ (congrArg (Formula.existsFreeTop (σ := language) Kind.raw)
    (congrArg₂ Formula.conj rfl ?_))
  · apply congrArg (fun t : Actual slot S => inst (P.existsFreeTop Kind.raw) t)
    funext _ i
    cases i with
    | here => rfl
    | there j => cases j
  · apply congrArg (fun t : Actual Two B => inst P t)
    funext _ i
    cases i with
    | here => rfl
    | there j => cases j with
      | here => rfl
      | there k => cases k

abbrev value (P : HF.Formula 2) := ambient P (SetArithmetic.two (top : Raw B) (old top))
abbrev witness (P : HF.Formula 2) := evidence (guard top) (value P)
abbrev reflected (P : HF.Formula 2) : Form S :=
  ((witness P).existsFreeTop Kind.raw).imp (bounded (old cutoff) (witness P))

private theorem reflectedEq (P : HF.Formula 2) :
    graphLaw (old cutoff) (counterexample (.imp P .bot)) arg = reflected P := by
  have step : pullNext (counterexample (.imp P .bot)) arg = witness P := by
    unfold counterexample pullNext
    let t : Actual (.raw :: ScopeTransfer.slots 1) B :=
      VariableSubstitution.liftFree Kind.raw arg
    refine congrArg₂ Formula.conj (subst_guard top t) (congrArg Formula.neg ?_)
    change inst (ambientPattern (.imp P .bot)) t = _
    erw [ambientPattern,substAmbient,ambient,ambient]
    refine congrArg (fun ρ => (ambient P ρ).imp .falsum) ?_
    exact funext (Fin.cases rfl fun i => Fin.cases rfl (fun j => nomatch j) i)
  erw [graphLaw,existence,subst_exists,step]

theorem reflectAtOwner (P : HF.Formula 2) (ht : failureTest (.imp P .bot) ∈ standard requests) :
    Deduction (liftHyps .raw context) (low.imp (reflected P)) 5961 110 := by
  have d := one (reflect (counterexample (.imp P .bot)) (cutAt slot) (single slot)) ht rfl
  change Deduction (liftHyps .raw context)
    (low.imp (inst (graphLaw (cutAt slot) (counterexample (.imp P .bot)) (single slot)) insertNum))
    5961 110 at d
  erw [liftLaw (counterexample (.imp P .bot)),reflectedEq] at d
  exact d

end Q5Bounds.Frontend.Source.Forcing.Realize.Critical.Local.Owner
