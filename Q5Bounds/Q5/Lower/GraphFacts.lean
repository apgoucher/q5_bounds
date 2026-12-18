import Q5Bounds.Compiler.Heredity
import Q5Bounds.Compiler.Representatives
import Q5Bounds.Q5.Lower.GraphBundle
import Q5Bounds.Q5.Lower.GraphSemantics

namespace Q5Bounds.Q5.Lower.GraphKit
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus
open GraphSetup (names)
open RawEventualHeredity (nameEquality)
open RawMemberRepresentative (quotientMember)

abbrev Two : Ctx := [.raw,.raw]
private abbrev x : Raw Two := .fvar .here
private abbrev y : Raw Two := .fvar (.there .here)

def rep : Form Two :=
  ((below (.fvar .here) (.fvar (.there (.there .here)))).conj
    (nameEquality (.fvar (.there .here)) (.fvar .here))).existsFreeTop Kind.raw

def moves (P : Form Two) := Test.move P (fun i => by cases i with
  | there j => cases j with
    | there k => cases k)

private def transitivity : ScopedFinite.Proof [] ([] : Assumptions names)
    ((((below (.fvar .here) (.fvar (.there .here))).imp
      ((below (.fvar (.there .here)) (.fvar (.there (.there .here)))).imp
        (below (.fvar .here) (.fvar (.there (.there .here)))))).forallFreeTop Kind.raw
        |>.forallFreeTop Kind.raw |>.forallFreeTop Kind.raw)) :=
  .allI (.allI (.allI (.belowTrans _ _ _)))

private abbrev x' : Raw (.raw::.raw::names) := .fvar .here
private abbrev y' : Raw (.raw::.raw::names) := .fvar (.there .here)
private def containment : ScopedFinite.Proof [] ([] : Assumptions names)
    (((member x' y').imp (below x' y')).forallFreeTop Kind.raw |>.forallFreeTop Kind.raw) :=
  .allI (.allI (.rawSmall _ _))

def essentials : List Test :=
  [.pairs, .deduction containment, .deduction transitivity,
   moves binaryEquality, moves (nameEquality x y), moves (quotientMember x y),
   moves (RawAccessibleNames.guard x), moves rep]

end Q5Bounds.Q5.Lower.GraphKit
