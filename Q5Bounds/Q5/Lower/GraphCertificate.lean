import Q5Bounds.Embeddings.Certificate
import Q5Bounds.Q5.Lower.GraphHierarchyZF
import Q5Bounds.Q5.Lower.GraphWitness

namespace Q5Bounds.Q5.Lower.GraphKit
open LaverWA0
open SetArithmetic (three)
open Q5Bounds.DoughertyJech.Embeddings
open Relations (Basic subF resultF)

def subTest : Test := ambientTest (subF 0 1 : HF.Formula 2)
def opTest (op : Basic) : Test := ambientTest (resultF op 0 1 2 3 : HF.Formula 4)

def certificateMoves : List Test :=
  subTest :: [.bot,.imp,.eq,.mem,.all,.first,.lift,.const].map opTest

def certificateTests : List Test := certificateMoves ++ fixedHierarchyTests

private theorem operationDepth (op : Basic) : depth (Relations.formula op) ≤ 42 := by
  cases op <;> decide +kernel

private theorem resultDepth (op : Basic) : depth (resultF op 0 1 2 3 : HF.Formula 4) ≤ 50 := by
  let φ : HF.Formula 5 :=
    SetArithmetic.rename (Fin.cases 0 (three 1 2 3)) (Relations.formula op)
  let q := VonNeumannArithmetic.andF (.mem 0 1) φ
  have d : depth φ ≤ 42 := (depth_rename _ _).le.trans (operationDepth op)
  have dq : depth q ≤ 45 := by
    unfold q
    rw [depth_and, depth]
    omega
  change depth (.all (VonNeumannArithmetic.andF (.imp (.mem 0 4) q) (.imp q (.mem 0 4)))) ≤ _
  rw [depth, depth_and, depth, depth, depth, depth]
  omega

private theorem operations_size (ops : List Basic) :
    size (ops.map opTest ++ fixedHierarchyTests) ≤ 498 + 6 * ops.length := by
  induction ops with
  | nil =>
    rw [List.map_nil,List.nil_append]
    exact fixedHierarchyTests_size.trans (by decide)
  | cons op rest ih =>
    rw [List.map_cons,List.cons_append,List.length_cons,size]
    have operation : (opTest op).size ≤ 498 := by
      have d := resultDepth op
      apply (ambientTest_bound (resultF op 0 1 2 3 : HF.Formula 4)).trans
      omega
    omega

/-- Nine moves extend the eight fixed hierarchy tests. -/
theorem certificateTests_size : size certificateTests ≤ 552 := by
  have sub : subTest.size ≤ 498 := (ambientTest_bound (subF 0 1 : HF.Formula 2)).trans
    (by decide +kernel)
  rw [certificateTests,certificateMoves,List.cons_append,size]
  refine Nat.add_le_add_right (show _ ≤ 546 from ?_) 6
  exact max_le (sub.trans (by decide)) (operations_size _)

end Q5Bounds.Q5.Lower.GraphKit
