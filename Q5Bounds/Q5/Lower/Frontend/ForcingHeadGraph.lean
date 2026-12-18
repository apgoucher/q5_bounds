import Q5Bounds.Q5.Lower.Frontend.ForcingHeadGraphDomain
import Q5Bounds.Q5.Lower.Frontend.ForcingBearingGraph
import Q5Bounds.Q5.Lower.Frontend.CodeRankGround
import Q5Bounds.Q5.Lower.Frontend.CodeLinkNaturalTransfer

/-! # The remaining raw proof of the graph premise

The domain packet supplies a guarded raw owner A whose literal children
are precisely the guarded names below the right cutoff r. Each has a
guarded target under the common class key G. The following steps still
need priced deductions in the scope of that packet.

1. For raw x and w form the relation
   C(x,w) := ∃ y, edge G x y ∧ guard y ∧ guard w ∧ ordered(x,y,w).
   Here ordered is the ambient quotient formula. The child guard and
   the packet's edge give the inputs to three uses of Pairing. This
   supplies a witness w for each literal x in A.
2. Use the outer test with argument A, unary descriptor
   ∃ x, member x A ∧ C(x,w), and binary relation C. The binary
   class needs to encode the raw key as a parameter. Ordinary
   Collection for a pure membership formula does not supply it.
   For each child x the order tests put x below the new owner E.
   Collection gives a small w satisfying C, and the descriptor puts w
   in E. Conversely every literal w in E satisfies the descriptor.
   Consequently E is guarded.
3. Use quotient equality and membership transfer on actual edges,
   together with pair injectivity and uniqueness, to show that E
   represents the partial map on the quotient of A. An arbitrary
   representative of a point of A need not itself be below r.
   First open its literal witness, then transport along equality.
   Functionality, downward closure and the registered clause laws
   must all use this same E.
4. Follow Ground.common_sentence with E. The fixed hierarchy and
   Critical.stageGaps still need bounded proofs, including the
   dependent choice argument of Critical.dependentChoice. Assemble
   the eight witnesses of the graph sentence in the one scope.
   The semantic theorem Critical.gives has no height estimate here.

The final step below eliminates A and enters the closed result in the
decoder background. It reserves four levels for elimination and ten
for the existing setup translation. -/
noncomputable section
namespace Q5Bounds.Frontend.Source.Forcing.Realize.Critical.Local.GraphDomain
open Q5Bounds.Q5 Q5Bounds.Q5.Lower GraphKit
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Uniform (inputScope)
open Proof
open RawAccessibleNames (guard)
open SetProof (Background closedAtInput)
open SetProof.Prepared.Bearing (matrix)
open private SetProof.Prepared.Bearing.matrixDepth
  from Q5Bounds.Q5.Lower.Frontend.ForcingBearingGraph
open CodeInduction.ForcedFinish.Link.Accept.Natural (ambientCost)

abbrev scope := packet :: liftHyps .raw context

private theorem size : depth Critical.graph ≤ 704 := by
  change depth (VonNeumannArithmetic.ex (VonNeumannArithmetic.ex
    (VonNeumannArithmetic.ex (VonNeumannArithmetic.ex (VonNeumannArithmetic.ex
      (VonNeumannArithmetic.ex (VonNeumannArithmetic.ex
        (VonNeumannArithmetic.ex matrix)))))))) ≤ 704
  simp only [depth_ex]
  have h := SetProof.Prepared.Bearing.matrixDepth
  omega

/-- The remaining obligation in the raw context, with one domain
witness already selected and all its literal edges available. -/
def remaining : Prop :=
  Deduction scope (ambient Critical.graph Fin.elim0) (2^256) (2^254-14)

theorem inContext (proof : remaining) :
    Deduction context (ambient Critical.graph Fin.elim0) (2^256) (2^254-10) := by
  let goal : Form inputScope := ambient Critical.graph Fin.elim0
  have shift : goal.weakenFree Kind.raw = ambient Critical.graph Fin.elim0 := by
    rw [show goal = ambient Critical.graph Fin.elim0 from rfl,
      CodeInduction.ForcedFinish.Link.Accept.Natural.shift]
    exact congrArg (ambient Critical.graph) (funext fun i => i.elim0)
  have q : Deduction scope (goal.weakenFree Kind.raw) (2^256) (2^254-14) := by
    rw [shift]
    exact proof
  have low : formulaRank packet ≤ 100 := by decide +kernel
  have bound : formulaRank goal ≤ 18 + 4*704 :=
    (ambientCost Critical.graph Fin.elim0).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_left 4 size) _)
  apply (domainWithEdges.exE (q:=goal) q).enlarge
  · omega
  · decide

theorem addGraph {Ω : List (HF.Formula 1)} (b : Background Ω) (proof : remaining) :
    Background (closedAtInput Critical.graph :: Ω) :=
  b.consClosed (Vacant.closedAtSetup (inContext proof)) le_rfl (by decide)

end Q5Bounds.Frontend.Source.Forcing.Realize.Critical.Local.GraphDomain
end
