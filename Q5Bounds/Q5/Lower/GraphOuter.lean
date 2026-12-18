import Q5Bounds.Q5.Lower.GraphFacts
import Q5Bounds.Q5.Lower.OuterScheme

namespace Q5Bounds.Q5.Lower.GraphKit
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus
open GraphSetup (names)
open ScopedFinite.OuterScheme (proof)
open RawEventualStage (relation)

namespace Outer

abbrev inputs : Ctx := .cls::.cls::.raw::names

def subject : Raw inputs := .fvar (.there (.there .here))
def desc : Desc inputs := .rel .belongs (.cons (.bvar .here) (.cons (.fvar (.there .here)) .nil))
def binary : BinaryDesc inputs :=
  relation.substitute (.map
    (VariableSubstitution.cons (.bvar (.there .here))
      (VariableSubstitution.cons (.bvar .here)
        (VariableSubstitution.cons (.fvar .here) VariableSubstitution.empty)))
    VariableSubstitution.empty)

def test : Test :=
  .deduction (.allI (s := .raw) (.allI (s := .cls) (.allI (s := .cls)
    (proof subject desc [binary]))))

end Outer

def standard (ts : List Test) := essentials ++ Outer.test :: ts

end Q5Bounds.Q5.Lower.GraphKit
