import Q5Bounds.Q5.Lower.Frontend.SatisfactionActive
import Q5Bounds.Q5.Lower.Frontend.SatisfactionAtoms
import Q5Bounds.Q5.Lower.Frontend.TermLookup
import Q5Bounds.Q5.Lower.Frontend.TermRead
import Q5Bounds.Q5.Lower.Frontend.CodeRegion
import Q5Bounds.Q5.Lower.Frontend.Domain

/-! # A single numerical induction predicate for proof lines

The input is fixed throughout the induction. Each line is verified for
every decoder book, formula and assignment. The designated root is the
second component of the input. The decoder book retains the two tables
and the designation from the internal verifier. The rank-specific
theory obligation is isolated at tag 27.
-/
noncomputable section
namespace Q5Bounds.Frontend.CodeInduction.Line
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source.Forcing Source.Forcing.Arithmetic.Test
open GraphKit (depth quantify quantify_rank)
open ScopeTransfer (slots slot actuals)
open RawAccessibleNames (guard)
open SetArithmetic (two three)
open VonNeumannArithmetic
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open private Q5Bounds.Frontend.Source.Forcing.Arithmetic.Test.atoms
  from Q5Bounds.Q5.Lower.Frontend.SatisfactionAtoms

variable {F G : Ctx} {n : Nat}

private def both (p q : HF.Formula n) := andF (.imp p q) (.imp q p)

/-- Parameters U, D and root. Only the designation has a nonnumeric key. -/
def headerF : HF.Formula 3 :=
  .all (.all (both (andF (entry 3 1 0) (.imp (VonNeumannArithmetic.number 1) .bot))
    (andF (.eq 1 2) (.eq 0 4))))

/-- Parameters U and T. A row consists of a term, an assignment and its value. -/
def termsF : HF.Formula 2 :=
  .all (.imp (.mem 0 1) (.all (.imp (VonNeumannArithmetic.number 0) (.all
    (both (tripleF 4 1 2 0)
      ((Terms.recursion Terms.lookup (fun _ _ : Unit => False)).satF 3 2 1 0))))))

/-- Parameters U, D and T. Read atomic truth from the term table. -/
def diagramF : HF.Formula 3 :=
  .all (.imp (.mem 0 1) (.all (.imp (VonNeumannArithmetic.number 0)
    (both (entry 3 0 1)
      (SetArithmetic.rename (three 1 0 4) Q5Bounds.Frontend.Source.Forcing.Arithmetic.Test.atoms)))))

def requestRoot : Definable.Formula 2 :=
  .some (.eq (.var 1) (.pair (.var 0) (.var 2)))

def theoryNode : Definable.Formula 1 :=
  .some (.some (.eq (.var 2) (.pair (.var 1) (.pair (.lit 27) (.var 0)))))

/-- Only the theory leaves need the extra rank laws. The replay line
formula already includes reachability, the head and the live assignment. -/
def theoryF : HF.Formula 2 :=
  .all (.all (.all (.imp (SetArithmetic.rename (Decoder.four 4 2 1 0) replay.line)
    (.imp (theoryNode.compile (fun _ => 2))
      (SetArithmetic.rename (Decoder.four 3 4 1 0) satF)))))

/-- The region provides the common bounds and power sets needed for free
assignments. Ordered pairs alone would only cover bound extensions. -/
def closedF : HF.Formula 1 :=
  andF regionF <| andF (.all (.imp (VonNeumannArithmetic.number 0) (.mem 0 1)))
    (.all (.imp (.mem 0 1) (.all (.imp (.mem 0 2)
      (ex (andF (.mem 0 3) (ordered 2 1 0)))))))

/-- Slots are input, U, D, T and root. -/
def bookF : HF.Formula 5 :=
  andF (VonNeumannArithmetic.number 4) <| andF (Definable.pairAt requestRoot 0 4) <|
  andF (SetArithmetic.rename (three 1 2 4) headerF) <|
  andF (SetArithmetic.rename (two 1 3) termsF) <|
  andF (SetArithmetic.rename (three 1 2 3) diagramF) <|
  andF (SetArithmetic.rename (fun _ => 1) closedF) (SetArithmetic.rename (two 1 2) theoryF)

end Q5Bounds.Frontend.CodeInduction.Line
end
