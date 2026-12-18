import Q5Bounds.Q5.Lower.Frontend.CodeRowTermInductTable
import Q5Bounds.Q5.Lower.Frontend.CodeRowTermInductProgress
import Q5Bounds.Q5.Lower.Frontend.CodeRowTermLookupWrite
import Q5Bounds.Q5.Lower.Frontend.CodeRowTermLookupRead
import Q5Bounds.Q5.Lower.Frontend.CodeRowTermStep

/-! # Totality of the decoder on live stacks

Separate the lookup table, then run the numerical induction with the
table as a fixed parameter. The result mentions only the term book.
-/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Term
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two)
open Strong (Pf pad carry)
open HistoryAgreement.Graph (Ground)
open MP.Witness.Reach (Base)
open private Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n : Nat} {Γ : List (HF.Formula n)} {U T i σ : Fin n}

theorem totality (A : Base Γ) (G : Ground Γ U) (paid : Order.closed n law ∈ Γ)
    (h : Pf Γ (rename (two U T) Line.termsF) 8192)
    (live : Pf Γ (.mem σ U) 8192) (ni : Pf Γ (number i) 512) :
    Pf Γ (total T i σ) (2^232) := by
  have r : LookupRules := ⟨fun g a h => readLookup g a h,
    fun g a b u v h => writeLookup g a b u v h⟩
  have st : LocalStep := fun a g t b u v ih => step a g t b u v ih
  refine pad (withLookup (p:=total T i σ) (d:=2^231+20000) r G
    (by rw [totalSize];decide) ?_) (by decide)
  intro m Δ f ext L t
  have h' := carry ext h
  rw [Line.rename_comp,SetArithmetic.two_map] at h'
  rw [totalMap]
  exact byInduction st (A.map ext) (G.map ext) (DecoderArithmetic.Values.closedMap ext paid)
    t h' (carry ext live) (carry ext ni)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Term
end
