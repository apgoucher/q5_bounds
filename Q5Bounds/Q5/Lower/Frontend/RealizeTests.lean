import Q5Bounds.Q5.Lower.GraphChecks
import Q5Bounds.Q5.Lower.GraphEnclosure
import Q5Bounds.Q5.Lower.GraphNameSet
import Q5Bounds.Q5.Lower.GraphTable
import Q5Bounds.Q5.Lower.NameClauses
import Q5Bounds.Q5.Lower.NameSigns

/-! # A finite family of tests for forcing transfer

To transfer any formula over a bounded set of names we use the eight
operations on relations. Nesting tags in the first argument lets one
four-place test carry all eight. Tags use the empty set and the critical
ordinal, whose images are empty and nonempty respectively.
-/
noncomputable section
namespace Q5Bounds.Frontend.Source.Forcing.Realize
open LaverWA0 VonNeumannArithmetic
open Q5Bounds.Choice.SetForcing
open Q5Bounds.Q5.Lower GraphKit
open Q5Bounds.DoughertyJech.Embeddings.Relations
open SetArithmetic (two three rename)
variable {V : Type}

abbrev Test4 := HF.Formula 4

def branch (A B : Test4) : Test4 :=
  ex (ex (andF (ordered 1 0 2)
    (orF (andF (empty 1) (rename (NameTests.four 0 3 4 5) A))
         (andF (.imp (empty 1) .bot) (rename (NameTests.four 0 3 4 5) B)))))

def op (i : Basic) : Test4 := resultF i 0 1 2 3

def operations := branch
  (branch (branch (op .bot) (op .imp)) (branch (op .eq) (op .mem)))
  (branch (branch (op .all) (op .first)) (branch (op .lift) (op .const)))

def checkTest : Test4 := rename (three 0 1 2) Checks.formula

def tables := branch (branch (Table.specF atomic.equal) (Table.specF atomic.member))
  (branch (closedF 0) checkTest)

/-- The witness S contains every subset of a sufficiently high level.
Pair closure permits iterated tagging even for subsets of the level. -/
def bound : HF.Formula 2 :=
  andF (closedF 0) <| ex <| andF (.mem 2 0) <|
    andF (rename (fun _ => 0) Orders.regular) <|
    ex (andF (rename (two 0 1) levelFormula) (.all (.imp (subF 1 0) (.mem 0 3))))

def tests : NameTests :=
  ⟨NameTests.nameSet, bound, subF 0 1, ordered 0 1 2, operations, tables⟩

theorem four_map {n : Nat} (ρ : Fin n → V) (a b c d : Fin n) :
    ρ ∘ NameTests.four a b c d = NameTests.four (ρ a) (ρ b) (ρ c) (ρ d) :=
  funext (Fin.cases rfl fun i => congrFun (SetArithmetic.three_map ρ b c d) i)

end Q5Bounds.Frontend.Source.Forcing.Realize
