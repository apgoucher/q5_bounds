import Q5Bounds.Q5.Lower.Frontend.CodeOwnerSpecialise

/-! # Apply a binary test to the two level names and their cutoffs -/
namespace Q5Bounds.Frontend.Source.Forcing.Realize.Critical.Local.Owner
open Q5Bounds.Q5 Q5Bounds.Q5.Lower GraphKit
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Uniform (inputScope)
open Proof

open RawAccessibleNames (guard)
open GraphEntry (slots)

abbrev two (x y : Raw B) : Actual Two B :=
  VariableSubstitution.cons x (VariableSubstitution.cons y VariableSubstitution.empty)

private def vals : Actual (slots Two) B :=
  VariableSubstitution.cons (old top) (VariableSubstitution.cons top
    (two (old (old start)) (old (old image))))

theorem transport (P : Form Two) (h : moves P ∈ standard requests) :
    Deduction bothVars (stage (inst P (two (old top) (old (old start))))
      (inst P (two top (old (old image))))) 5961 116 := by
  have d := underTwo (GraphKit.transfer P (label (slots Two))
    (GraphKit.source Two) (GraphKit.target Two)) vals h rfl
  change Deduction bothVars (stage
    ((inst P (GraphKit.source Two)).substituteFree (plug₂ vals))
    ((inst P (GraphKit.target Two)).substituteFree (plug₂ vals))) _ _ at d
  rw [inst_subst,inst_subst] at d
  have left : Eq (α := Actual Two B) (fun i => (GraphKit.source Two i).substituteMapped
      VariableSubstitution.boundId (plug₂ vals)) (two (old top) (old (old start))) := by
    funext _ i
    cases i with
    | here => rfl
    | there j => cases j with
      | here => rfl
      | there k => cases k
  have right : Eq (α := Actual Two B) (fun i => (GraphKit.target Two i).substituteMapped
      VariableSubstitution.boundId (plug₂ vals)) (two top (old (old image))) := by
    funext _ i
    cases i with
    | here => rfl
    | there j => cases j with
      | here => rfl
      | there k => cases k
  rw [left,right] at d
  exact d

end Q5Bounds.Frontend.Source.Forcing.Realize.Critical.Local.Owner
