import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericCompactFull
import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericTables
import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericEmitOperator
import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericTrack
import Q5Bounds.Q5.Lower.Frontend.CodeSitePositiveProofRows

/-! # The five Separation tests used in the comparison proof -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan
open Q5Bounds.Q5.Lower
open LaverWA0 CodeInduction
open GraphKit (depth)
variable {Λ : List (HF.Formula 0)}

attribute [local irreducible] combined Rest.rest

def profile : List (HF.Formula 5) :=
  [unionTest, Prefix.test, Least.family Index.Emit.operator, Index.Emit.operator,
    Truth.test (combined Rest.rest) (Truth.term (combined Rest.rest))]

theorem profileSize : ∀ p ∈ profile, depth p ≤ 9000 := by
  intro p hp
  simp only [profile,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl
  · exact unionTestSize.trans (by decide)
  · exact Prefix.testSize.trans (by decide)
  · rw [Least.familyDepth]
    exact (Nat.add_le_add_right Index.Emit.operatorDepth _).trans (by decide)
  · exact Index.Emit.operatorDepth.trans (by decide)
  · have sg := combinedSize (Rest.small.trans (by decide))
    exact (Truth.size sg (Truth.termSize sg)).trans (by decide)

def Registered (Λ : List (HF.Formula 0)) :=
  ∀ p ∈ profile, RawSeparate.sepF p ∈ Λ

theorem Registered.union (b : Registered Λ) : RawSeparate.sepF unionTest ∈ Λ :=
  b _ List.mem_cons_self

theorem Registered.prefixes (b : Registered Λ) : RawSeparate.sepF Prefix.test ∈ Λ :=
  b _ (.tail _ List.mem_cons_self)

theorem Registered.filters (b : Registered Λ) :
    Filters Λ (combined Rest.rest) Index.Emit.operator (Truth.term (combined Rest.rest)) :=
  ⟨Index.Emit.operatorDepth, Truth.termSize (combinedSize (Rest.small.trans (by decide))),
    Index.Emit.operatorPositive, b _ (.tail _ (.tail _ List.mem_cons_self)),
    b _ (.tail _ (.tail _ (.tail _ List.mem_cons_self))),
    b _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self))))⟩

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan
end
