import Q5Bounds.Q5.Lower.GraphFacts

namespace Q5Bounds.Q5.Lower.GraphKit
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus
open MoveLive (formulaRank)
open RawAccessibleNames (guard)

def levelPattern : Form Two :=
  ((member (.fvar .here) (.fvar (.there .here))).iff
    ((below (.fvar .here) (.fvar (.there (.there .here)))).conj (guard (.fvar .here))))
      |>.forallFreeTop Kind.raw

def levelReflection : Test :=
  .reflect (U := [.raw]) levelPattern (fun i => by cases i with | there j => cases j)

def levelTransfer : Test := moves levelPattern
def levelTests := [levelReflection,levelTransfer]

theorem levelReflection_size : levelReflection.size = 52 := by
  change 0 + 2 * formulaRank (reflectTest (U := [.raw]) levelPattern) + 10 = _
  rw [reflectRank]
  rfl

theorem levelTransfer_size : levelTransfer.size = 68 := by
  change 0 + 2 * formulaRank (moveTest levelPattern) + 10 = _
  rw [moveRank]
  rfl

end Q5Bounds.Q5.Lower.GraphKit
