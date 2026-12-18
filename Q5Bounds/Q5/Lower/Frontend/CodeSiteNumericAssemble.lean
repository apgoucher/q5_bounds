import Q5Bounds.Q5.Lower.Frontend.CodeSitePositiveProofRows
import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericProfile
import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericEmitOperator

/-! # Both filters for the concrete numerical comparison

The only closure proof used here is for the syntax constructors. The
emission rules, choice of both sets, and the truth-bit readback are
derived in the scope in which the sets actually occur.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan
open Q5Bounds.Q5.Lower
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open LaverWA0 VonNeumannArithmetic CodeInduction
open GraphKit (depth)
open Source.Forcing.Arithmetic.Test (numeralF tagged)
open Source.Forcing.Decoder (four)
open Strong (Pf)
open Row.MP (sat)
open HistoryAgreement.Graph (Ground)
variable {n d j : Nat} {Γ : List (HF.Formula n)} {s : Fin 6 → Fin n}
    {Λ : List (HF.Formula 0)} {G good : HF.Formula 1} {R : HF.Formula 5}
    {U H T D : Fin n} {ρ : Fin 4 → Fin n}

attribute [local irreducible] combined Rest.rest

def Closed (Λ : List (HF.Formula 0)) (G : HF.Formula 1) :=
  SyntaxRules Λ G (combined Rest.rest) Index.Emit.operator (Truth.term (combined Rest.rest))

theorem ofGrammar (b : Registered Λ) (rules : Closed Λ G) :
    ScanTables Λ G (combined Rest.rest) := by
  have sg := combinedSize (Rest.small.trans (by decide))
  intro n Γ s h
  exact tables sg b.filters (fun A G d h => Index.Emit.closure A G d h) rules h

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan
end
