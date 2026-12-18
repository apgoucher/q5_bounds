import Q5Bounds.Q5.Lower.ClockRank
import Q5Bounds.Q5.Lower.CodePair
import Q5Bounds.Q5.Lower.Reduction

/-! # Converting quadratic pairing depth to the input allowance

Even a proof of the shortest existential has the expanded outer
quantifier and domain guard in its conclusion. -/

namespace Q5Bounds.Q5.Lower.CodePair
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open WholenessProof (lang)
open private Q5Bounds.Q5.Lower.Clock.nodes Q5Bounds.Q5.Lower.Clock.tupleBound
  from Q5Bounds.Q5.Lower.ClockRank
open private LaverWA0.SetArithmetic.ex LaverWA0.SetArithmetic.conj LaverWA0.SetArithmetic.neg
  from Q5Bounds.Theory.Arithmetic

variable {T : Theory lang} {p : Matrix}

theorem minLength (d : Request T p) : 11 ≤ proofSize d := by
  let e : Sentence Item1SchemaChallenge.sig := .existsE Item1IntrinsicQuantified.N p
  let q := SetArithmetic.sentence ArithmeticPath.canonical e
  have len : Q5Bounds.Q5.Lower.Clock.nodes q ≤ formulaSize (RawEndpoint.translation e) :=
    Q5Bounds.Q5.Lower.Clock.tupleBound q (B := []) Fin.elim0
  have shell : 10 ≤ Q5Bounds.Q5.Lower.Clock.nodes q := by
    unfold q e SetArithmetic.sentence Item1IntrinsicQuantified.N
    rw [SetArithmetic.formula]
    simp only [LaverWA0.SetArithmetic.ex,LaverWA0.SetArithmetic.conj,
      LaverWA0.SetArithmetic.neg,Q5Bounds.Q5.Lower.Clock.nodes]
    omega
  have full : 0 + formulaSize (RawEndpoint.translation e) + 1 ≤ proofSize d :=
    conclusionCost d
  omega

private theorem absorbs {n : Nat} (h : 11 ≤ n) : 128*(n+1)+2 ≤ 2^n := by
  induction n,h using Nat.le_induction with
  | base => decide
  | succ n _ ih => rw [Nat.pow_succ]; omega

theorem fits (d : Request T p) {x y : Nat}
    (l : x ≤ bound (128*(proofSize d+1))) (r : y ≤ bound (128*(proofSize d+1))) :
    join x y ≤ expand (proofSize d) :=
  (step l r).trans (mono (absorbs (minLength d)))

end Q5Bounds.Q5.Lower.CodePair
