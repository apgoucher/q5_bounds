import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericScanEntries
import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericRest

/-! # Preserving arithmetic and quantified child rows on table inclusion

Only positive child entries move to the larger table. The witnesses, the
stack graphs, and the arithmetic tests on the outputs are unchanged. In
particular the order comparison uses its existing dummy-extended stack.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
variable {n : Nat} {A B x y a b s z o u i e : Fin n}

/-- The second child row has the same arithmetic requirement at the two
tables, even for the signed truth tests of equality and order. -/
theorem Change.second (k : Rest.Kind) :
    Change A B (k.second A y s b u o) (k.second B y s b u o) :=
  .ex (.both (.entry (by decide : 0 ≤ 1)) .same)

/-- Addition, multiplication and the two comparisons share the same
positive shape. The argument s is arbitrary, including the stack with
a leading zero used in the order test. -/
theorem Change.two (k : Rest.Kind) :
    Change A B (k.two A x y s b o) (k.two B x y s b o) :=
  .ex (.both (.entry (by decide : 0 ≤ 1)) (.second k))

theorem Change.child :
    Change A B (Rest.child A y a i e) (Rest.child B y a i e) :=
  .ex (.both .same (.entry (by decide : 1 ≤ 1)))

theorem Change.children (every : Bool) :
    Change A B (Rest.children every A y a u e) (Rest.children every B y a u e) := by
  cases every
  · exact .ex (.both .same (.both .same .child))
  · exact .all (.imp (.imp .child))

theorem Change.signs (every : Bool) :
    Change A B (Rest.signs every A y a b z o u) (Rest.signs every B y a b z o u) :=
  .both (.imp (.children every)) (.imp (.children (!every)))

/-- Keep both stack equations and the witness for the evaluated bound,
then lift the chosen signed branch with that same bound. -/
theorem Change.bindResult (every : Bool) :
    Change A B (Rest.bindResult every A x y a b z o)
      (Rest.bindResult every B x y a b z o) :=
  .ex (.ex (.ex (.both .same (.both .same
    (.both (.entry (by decide : 0 ≤ 1)) (.signs every))))))

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan
end
