import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericJoin

/-! # The seventeen row tests before closure

The width counts bound slots in addition to the table. The count is
the number of implications preceding the parent entry. In particular
the child entries in the conclusion contribute to neither count.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan
open Q5Bounds.Q5.Lower
open LaverWA0 CodeInduction
open private headBody from Q5Bounds.Q5.Lower.Frontend.CodeSitePositiveProofHead
open private zeroBody from Q5Bounds.Q5.Lower.Frontend.CodeSitePositiveProofZero
open private constBody from Q5Bounds.Q5.Lower.Frontend.CodeSitePositiveProofConstant
open private tailBody from Q5Bounds.Q5.Lower.Frontend.CodeSitePositiveProofTail
open private nextBody from Q5Bounds.Q5.Lower.Frontend.CodeSitePositiveProofNext
open private negBody from Q5Bounds.Q5.Lower.Frontend.CodeSitePositiveBooleanNeg
open private GateKind.rowBody from Q5Bounds.Q5.Lower.Frontend.CodeSitePositiveBooleanBinary

inductive Policy where
  | head | zero | constant (v : Bool) | tail | next | neg | gate (g : GateKind)
  | add | mul | eq | lt | some | all

namespace Policy

def width : Policy → Nat
  | .head => 6 | .zero => 5 | .constant _ => 6 | .tail => 10
  | .next => 9 | .neg => 6 | .gate _ => 8
  | .add => 10 | .mul => 11 | .eq => 10 | .lt => 23 | .some => 28 | .all => 29

def count : Policy → Nat
  | .head => 3 | .zero => 3 | .constant _ => 4 | .tail => 6
  | .next => 6 | .neg => 3 | .gate _ => 4
  | .add => 6 | .mul => 7 | .eq => 6 | .lt => 19 | .some => 24 | .all => 25

def body : (p : Policy) → HF.Formula (1+p.width)
  | .head => headBody
  | .zero => zeroBody
  | .constant v => constBody v
  | .tail => tailBody
  | .next => nextBody
  | .neg => negBody
  | .gate g => GateKind.rowBody g
  | .add => Rest.addBody
  | .mul => Rest.mulBody
  | .eq => Rest.eqBody
  | .lt => Rest.ltBody
  | .some => Rest.someBody
  | .all => Rest.allBody

def law (p : Policy) := universals 1 p.width p.body

end Policy
end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan
end
