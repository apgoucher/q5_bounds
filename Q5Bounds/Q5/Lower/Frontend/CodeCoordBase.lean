import Q5Bounds.Q5.Lower.Frontend.CodeInduction
import Q5Bounds.Q5.Lower.Frontend.Costed

/-! # The raw coordinate formulas in a parameter context

The two laws are stated with the original coordinate test so that
binary comprehension can specialize them at its own free variables.
-/
namespace Q5Bounds.Frontend.CodeInduction.Quot
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive

variable {F : Ctx}

def coord (x y z : Raw F) : Form F :=
  RawRelationCodes.coordinates.substitute (.map (VariableSubstitution.cons x
    (VariableSubstitution.cons y (VariableSubstitution.cons z VariableSubstitution.empty)))
    VariableSubstitution.empty)

/-- Every ordered pair admits a code. -/
def pairAll (F : Ctx) : Form F :=
  let x : Raw (.raw :: .raw :: .raw :: F) := .fvar (.there (.there .here))
  let y : Raw (.raw :: .raw :: .raw :: F) := .fvar (.there .here)
  (((coord x y top).existsFreeTop Kind.raw).forallFreeTop Kind.raw).forallFreeTop Kind.raw

/-- A common code determines both coordinates, in the order x, y, a, b, z. -/
def pairUnique (F : Ctx) : Form F :=
  let G := Kind.raw :: Kind.raw :: Kind.raw :: Kind.raw :: Kind.raw :: F
  let x : Raw G := .fvar (.there (.there (.there (.there .here))))
  let y : Raw G := .fvar (.there (.there (.there .here)))
  let a : Raw G := .fvar (.there (.there .here))
  let b : Raw G := .fvar (.there .here)
  let body := (coord x y top).imp ((coord a b top).imp ((Formula.equal x a).conj (.equal y b)))
  ((((body.forallFreeTop Kind.raw).forallFreeTop Kind.raw).forallFreeTop Kind.raw).forallFreeTop
    Kind.raw).forallFreeTop Kind.raw

theorem rank_coord (x y z : Raw F) : formulaRank (coord x y z) = 8 := rfl

theorem rank_pairAll (F : Ctx) : formulaRank (pairAll F) = 12 := by
  simp only [pairAll,Proof.formulaRank_all,Proof.formulaRank_ex,rank_coord]
  rfl

theorem rank_pairUnique (F : Ctx) : formulaRank (pairUnique F) = 21 := by
  simp only [pairUnique,Proof.formulaRank_all,formulaRank,rank_coord]
  rfl

end Q5Bounds.Frontend.CodeInduction.Quot
