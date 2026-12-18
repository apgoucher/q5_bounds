import Q5Bounds.Q5.Lower.Frontend.CodeOwnerReflect

/-! # Reflection with two independently marked parameters -/
namespace Q5Bounds.Frontend.Source.Forcing.Realize.Critical.Local.Owner.Binary
open Q5Bounds.Q5 Q5Bounds.Q5.Lower GraphKit
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Uniform (inputScope)
open Proof

open GraphSetup (names)
open RawAccessibleNames (guard)
open private Q5Bounds.Q5.Lower.GraphKit.ambient_rank from Q5Bounds.Q5.Lower.GraphExistence

open private bundleRank testRank from Q5Bounds.Q5.Lower.Frontend.CodeGraph

private abbrev V : Ctx := .raw :: B
private abbrev slot : Ctx := [.raw,.raw]
private def arg : Actual slot B :=
  VariableSubstitution.cons top (VariableSubstitution.cons (old top) VariableSubstitution.empty)
private def insertNum : Actual (.raw :: .raw :: names) B :=
  VariableSubstitution.of_renaming
    (VariableRenaming.lift (VariableRenaming.lift (VariableRenaming.weaken Kind.num)))

private theorem twoSlots (P : Form (.raw :: .raw :: names)) {t : Test}
    (h : t ∈ standard requests)
    (eq : t.statement = (P.forallFreeTop Kind.raw).forallFreeTop Kind.raw) :
    Deduction (liftHyps .raw (liftHyps .raw context)) (inst P insertNum) 5961 112 := by
  have d := test h
  rw [eq,weaken_forall,rename_forall] at d
  have a := opened (opened d)
  rw [show P.renameFree (VariableRenaming.lift (VariableRenaming.lift
    (VariableRenaming.weaken Kind.num))) = inst P insertNum from
    (Formula.substituteMapped_of_renaming _ P).symm] at a
  have bound := testRank bundleRank h
  rw [eq,formulaRank_all,formulaRank_all] at bound
  rw [formulaRank_all,show formulaRank (inst P insertNum) = formulaRank P from
    formulaRank_subst P _] at a
  exact a.enlarge (by omega) le_rfl

private theorem liftLaw (P : Form (.raw :: slot)) :
    inst (graphLaw (cutAt slot) P (single slot)) insertNum = graphLaw (old (old cutoff)) P arg := by
  change ((existence P (single slot)).substituteFree insertNum).imp
    (inst (bounded (cutAt slot) (pullNext P (single slot))) insertNum) = _
  unfold existence bounded
  rw [inst_subst,subst_exists _ insertNum]
  change (inst (P.existsFreeTop Kind.raw) _).imp
    (((below top (old (old (old cutoff)))).conj
    ((pullNext P (single slot)).substituteFree
      (VariableSubstitution.liftFree Kind.raw insertNum))).existsFreeTop Kind.raw) = _
  unfold pullNext
  rw [inst_subst]
  refine congrArg₂ Formula.imp ?_ (congrArg (Formula.existsFreeTop (σ := language) Kind.raw)
    (congrArg₂ Formula.conj rfl ?_))
  · apply congrArg (fun t : Actual slot B => inst (P.existsFreeTop Kind.raw) t)
    funext _ i
    cases i with
    | here => rfl
    | there j => cases j with
      | here => rfl
      | there k => cases k
  · apply congrArg (fun t : Actual (.raw::slot) V => inst P t)
    funext _ i
    cases i with
    | here => rfl
    | there j => cases j with
      | here => rfl
      | there k => cases k with
        | here => rfl
        | there l => cases l

abbrev value (P : HF.Formula 3) := ambient P (SetArithmetic.three (top : Raw V) (old top) (old (old top)))
abbrev witness (P : HF.Formula 3) := evidence (guard top) (value P)
abbrev reflected (P : HF.Formula 3) : Form B :=
  ((witness P).existsFreeTop Kind.raw).imp (bounded (old (old cutoff)) (witness P))

private theorem reflectedEq (P : HF.Formula 3) :
    graphLaw (old (old cutoff)) (counterexample (.imp P .bot)) arg = reflected P := by
  have step : pullNext (counterexample (.imp P .bot)) arg = witness P := by
    unfold counterexample pullNext
    let t : Actual (.raw :: ScopeTransfer.slots 2) V :=
      VariableSubstitution.liftFree Kind.raw arg
    refine congrArg₂ Formula.conj (subst_guard top t) (congrArg Formula.neg ?_)
    change inst (ambientPattern (.imp P .bot)) t = _
    erw [ambientPattern,substAmbient,ambient,ambient]
    refine congrArg (fun ρ => (ambient P ρ).imp .falsum) ?_
    exact funext (Fin.cases rfl fun i => Fin.cases rfl (Fin.cases rfl fun j => j.elim0) i)
  erw [graphLaw,existence,subst_exists,step]

theorem reflectAtOwner (P : HF.Formula 3) (ht : failureTest (.imp P .bot) ∈ standard requests) :
    Deduction (liftHyps .raw (liftHyps .raw context))
      ((below top (old (old cutoff))).imp ((below (old top) (old (old cutoff))).imp
        (reflected P))) 5961 112 := by
  have d := twoSlots (reflect (counterexample (.imp P .bot)) (cutAt slot) (single slot)) ht rfl
  change Deduction (liftHyps .raw (liftHyps .raw context))
    ((below top (old (old cutoff))).imp ((below (old top) (old (old cutoff))).imp
      (inst (graphLaw (cutAt slot) (counterexample (.imp P .bot)) (single slot)) insertNum)))
    5961 112 at d
  erw [liftLaw (counterexample (.imp P .bot)),reflectedEq] at d
  exact d

theorem registered : failureTest (.imp Orders.badF .bot) ∈ standard requests :=
  inOrders (List.mem_append_right _ (List.mem_append_left _
    (List.mem_append_right _ (.head _))))

end Q5Bounds.Frontend.Source.Forcing.Realize.Critical.Local.Owner.Binary
