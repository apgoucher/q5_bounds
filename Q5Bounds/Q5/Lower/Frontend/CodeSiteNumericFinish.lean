import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericGateSquare
import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericRemaining
import Q5Bounds.Q5.Lower.Frontend.CodeSiteFunded

/-! # Registration of both scans at the reflection site -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Funded
open Q5Bounds.Q5.Lower
open LaverWA0
open CodeInduction
open GraphKit (depth)
open Prepared.Comparison.Root.Proof
open Prepared.Comparison.Root.Proof.Rest (rest)
open Prepared.Comparison.Root (ScanTables)
variable {ps : List (HF.Formula 5)}

open Scan.Truth.Arithmetic (clause clauseSmall)

def comparison (ps : List (HF.Formula 5)) :=
  Scan.profile ++ (clause false :: clause true :: ps)

theorem comparisonSmall (h : ∀ p ∈ ps, depth p ≤ 210) : ∀ p ∈ comparison ps, depth p ≤ 9000 := by
  intro p i
  rcases List.mem_append.mp i with i | i
  · exact Scan.profileSize p i
  rcases List.mem_cons.mp i with rfl | i
  · exact (clauseSmall false).trans (by decide)
  rcases List.mem_cons.mp i with rfl | i
  · exact (clauseSmall true).trans (by decide)
  exact (h _ i).trans (by decide)

theorem registered : Scan.Registered (adjoinF :: extra (comparison ps)) :=
  fun _ i => .tail _ (List.mem_map_of_mem (f:=RawSeparate.sepF)
    (List.mem_append_right schemaTables (.tail _ (.tail _ (.tail _ (.tail _
      (List.mem_append_left _ i)))))))

theorem arithmeticPaid (mul : Bool) :
    RawSeparate.sepF (clause mul) ∈ adjoinF :: extra (comparison ps) := by
  have h : clause mul ∈ clause false :: clause true :: ps := by
    cases mul
    · exact List.mem_cons_self
    exact .tail _ List.mem_cons_self
  exact .tail _ (List.mem_map_of_mem (f:=RawSeparate.sepF)
    (List.mem_append_right schemaTables (.tail _ (.tail _ (.tail _ (.tail _
      (List.mem_append_right Scan.profile h)))))))

/-- All term and formula cases hold for the two scans at this site.
The predicate and all Separation instances are fixed before any proof
or arithmetic assignment is supplied to the verifier. -/
theorem scanTables :
    ScanTables (adjoinF :: extra (comparison ps)) Prepared.Tag.rankF (combined rest) :=
  Scan.ofGrammar registered
    (Scan.Truth.grammar registered List.mem_cons_self termPaid arithmeticPaid)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Funded
end
