import Q5Bounds.Compiler.Bisimulation

/-! # Numeral membership and equality in the three-sorted language -/

namespace LaverWA0.RawEventualStage

open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus

/-- All raw and numerical inputs to the primitive numeral-membership rule
are bound inside this statement, including nonstandard numerical inputs. -/
def numeralLaw (F : Ctx) : Form F :=
  let x : Raw (.num::.raw::F) := .fvar (.there .here)
  let n : Expr (.num::.raw::F) .num := .fvar .here
  (((member x (nu n)).iff (numeralMembers x n)).forallFreeTop Kind.num).forallFreeTop Kind.raw

abbrev relation := RawRelationCodes.classPairs RawRelationCodes.coordinates

end LaverWA0.RawEventualStage

namespace LaverWA0.RawEventualHeredity

open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder

open CutoffCompactness ScopeCalculus RawBisimulation

open RawRelationCodes (classPairs coordinates)

abbrev relation := classPairs coordinates

private abbrev slots {F : Ctx} (x y : Raw F) : Actual [Kind.raw,.raw] F :=
  VariableSubstitution.cons x (VariableSubstitution.cons y VariableSubstitution.empty)

private def eqOpen : Form [Kind.raw,.raw] :=
  (equalityPattern relation).substitute (.map
    (slots (.fvar .here) (.fvar (.there .here))) VariableSubstitution.empty)

/-- Hereditary equality at two raw terms in an arbitrary source scope. -/
def nameEquality {F : Ctx} (x y : Raw F) : Form F := inst eqOpen (slots x y)

end LaverWA0.RawEventualHeredity
