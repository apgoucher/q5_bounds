import Q5Bounds.Q5.Lower.Frontend.SatisfactionParser
import Q5Bounds.Q5.Lower.GraphExistence

noncomputable section
namespace Q5Bounds.Frontend.CodeInduction.Line
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source.Forcing Source.Forcing.Arithmetic.Test
open GraphKit (ambientPattern ambientPattern_bound depth)
open ScopeTransfer (actuals)

variable {F : Ctx} {n : Nat}

/-- The membership argument of the recursion affects only its semantic
fields. Its formula is identical for every interpretation. -/
def satF : HF.Formula 4 :=
  (decoder.recursion (fun _ _ : Unit => False)).satF 0 1 2 3

def read (p : HF.Formula n) (ρ : Fin n → Raw F) : Form F :=
  inst (ambientPattern p) (actuals n ρ)

theorem read_rank (p : HF.Formula n) (ρ : Fin n → Raw F) :
    formulaRank (read p ρ) ≤ 18 + 4 * depth p := by
  rw [read,inst,Formula.substituteFree,formulaRank_subst]
  exact ambientPattern_bound _

end Q5Bounds.Frontend.CodeInduction.Line
end
