import Q5Bounds.Compiler.Syntax
import Q5Bounds.Foundation.Logic.Semantics

/-! # The three-sorted language and class comprehension -/

namespace LaverWA0.CutoffCompactness

open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder

inductive Kind | num | raw | cls deriving DecidableEq
inductive Func | zero | succ | add | mul | numeralName | graph | cutoff (i : Nat)
inductive Rel | member | belongs | below | graphAt | equivName

abbrev language : Signature where
  SortSymbol := Kind
  FuncSymbol := Func
  RelSymbol := Rel
  funcDomain
    | .succ | .numeralName => [.num]
    | .add | .mul => [.num, .num]
    | _ => []
  funcCodomain
    | .graph => .cls
    | .numeralName | .cutoff _ => .raw
    | _ => .num
  relDomain
    | .member | .below | .equivName => [.raw, .raw]
    | .belongs => [.raw, .cls]
    | .graphAt => [.cls, .raw, .raw]

abbrev Model := Structure.{0,0,0,0} language

private abbrev rawMembership : Item1Comprehension.Membership language .raw .cls := ⟨.belongs, rfl⟩

/-- Full class comprehension with raw, numerical and class parameters. The
new class variable is fresh, even if the body quantifies over classes. -/
def comprehension {F : SortContext language} (body : OpenFormula language (.raw :: F)) :
    Sentence language :=
  Metatheory.Formula.forall_close (Item1Comprehension.comprehension rawMembership body)

end LaverWA0.CutoffCompactness
