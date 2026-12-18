import Q5Bounds.Compiler.Calculus

/-! # Heredity as membership in every progressive class -/

namespace LaverWA0.RawAccessibleNames

open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder CutoffCompactness ScopeCalculus

private abbrev top {F s} : Expr (s :: F) s := .fvar .here
private abbrev wk {F s} (t : Kind) (x : Expr F s) := x.weakenFree t
private abbrev belongs {F} (x : Raw F) (C : Cls F) : Form F := .rel .belongs (.cons x (.cons C .nil))

private def progressive {F} (C : Cls F) : Form F :=
  ((((member top (wk .raw (top (F := F)))).imp
     (belongs top (wk .raw (wk .raw C)))).forallFreeTop Kind.raw).imp
        (belongs top (wk .raw C))).forallFreeTop Kind.raw

def guard {F} (x : Raw F) : Form F :=
  ((progressive top).imp (belongs (wk .cls x) top)).forallFreeTop Kind.cls

end LaverWA0.RawAccessibleNames
