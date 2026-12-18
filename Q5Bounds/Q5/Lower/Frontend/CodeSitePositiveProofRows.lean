import Q5Bounds.Q5.Lower.Frontend.CodeSitePositiveProofNext
import Q5Bounds.Q5.Lower.Frontend.CodeSitePositiveProofBundle
import Q5Bounds.Q5.Lower.Frontend.CodeSitePositiveBooleanNeg
import Q5Bounds.Q5.Lower.Frontend.CodeSitePositiveBooleanGates

/-! # Remaining tests for the positive arithmetic comparison

All the laws below must hold for the same finite set of occupied cells.
We include both variable rules, numerical zero, the two truth constants,
successor, and every truth function in the fixed part. The open part
covers binary arithmetic, comparisons and the bounded quantifiers.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof
open Q5Bounds.Q5.Lower
open LaverWA0
open VonNeumannArithmetic (andF)
open GraphKit (depth depth_and)
open MatrixEval (E P bvar equal ltCode op exCode allCode)
open MatrixEval.Coding (pair)
open MatrixEval.Table (x y a b u v z t f one plus times out yes tm atom connective binder
  someChild allChildren testTerms testFormulas)
variable {good : HF.Formula 1} {G : HF.Formula 1} {Ω : List (HF.Formula 1)}

def rows : List (HF.Formula 1) :=
  [tailLaw, nextLaw, negLaw, GateKind.both.rowLaw, GateKind.either.rowLaw,
    GateKind.arrow.rowLaw, GateKind.iff.rowLaw]

variable {rest : HF.Formula 1}

theorem rowsSize (small : depth rest ≤ 975) : depth (bundle rows rest) ≤ 996 := by
  have each : ∀ p ∈ rows, depth p ≤ 975 := by
    intro p hp
    simp only [rows,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact tailSize.trans (by decide)
    · exact nextSize.trans (by decide)
    · exact negSize.trans (by decide)
    all_goals exact (GateKind.rowSize _).trans (by decide)
  exact (bundleSize each small).trans (by decide)

def combined (rest : HF.Formula 1) := specification (bundle rows rest)

theorem combinedSize (small : depth rest ≤ 975) : depth (combined rest) ≤ 1000 :=
  specSize (rowsSize small)

structure CoreChecks (good : HF.Formula 1) : Prop where
  add : Check good (tm 2 (plus u v)) (2^242)
  mul : Check good (tm 3 (times u v)) (2^242)
  eq : Check good (atom (equal x y) a (.eq u v)) (2^242)
  lt : Check good (atom (ltCode x y) (pair z a) (.lt u v)) (2^242)
  some : Check good (binder (exCode x y) (someChild one) (allChildren z)) (2^242)
  all : Check good (binder (allCode x y) (allChildren one) (someChild z)) (2^242)

theorem completeRows (small : depth rest ≤ 975) (s : CoreChecks (combined rest)) :
    TermChecks (combined rest) ∧ FormulaChecks (combined rest) := by
  have atRow {p} (h : p ∈ rows) : Clause (combined rest) p :=
    registered (rowsSize small) (by decide) h
  have gate (k : GateKind) : Clause (combined rest) k.rowLaw := by
    apply atRow
    cases k
    · exact .tail _ (.tail _ (.tail _ List.mem_cons_self))
    · exact .tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))
    · exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self))))
    · exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))))
  exact ⟨⟨checkTail (atRow List.mem_cons_self),checkNext (atRow (.tail _ List.mem_cons_self)),
    s.add,s.mul⟩,⟨s.eq,s.lt,checkNeg (atRow (.tail _ (.tail _ List.mem_cons_self))),
      GateKind.check .both (gate .both),GateKind.check .either (gate .either),
      GateKind.check .arrow (gate .arrow),GateKind.check .iff (gate .iff),s.some,s.all⟩⟩

theorem verifiedRows (small : depth rest ≤ 975) (p : Prepare Ω G (combined rest))
    (s : CoreChecks (combined rest)) : Verification Ω G :=
  verification (rowsSize small) p (completeRows small s).1 (completeRows small s).2

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof
end
