import Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemeSeparation
import Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemeCollection
import Q5Bounds.Q5.Lower.Frontend.CodeSiteTagInterpret
import Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemeAtomScan
import Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemeSentence
import Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemeBinary
import Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemeQuant

/-! # All seven checks of the internal schema verifier -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Tag.Scheme
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction Row Row.Rejection
open GraphKit (depth depth_and depth_ex depth_rename)
open Strong (Pf K fit pad carry get extra ap)
open SetArithmetic (rename)
open Row.MP (sat satMap satDepth)
open Source.Forcing.Arithmetic.Test (pairF numeralF tagged)
open Source.Forcing.Decoder (four four_map)
open MP.Witness.Reach (Base)
open Probe.Logic.Special.Alignment (bound boundMap boundSize same sameMap sameSize
  payload payloadMap payloadSize tagSmall index indexMap indexSize Address)
open private Line.rename_and Line.rename_ex Line.rename_number Line.rename_pair
  Line.rename_num Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {P Q : HF.Formula n}
    {U D T s t i j h x y a b z r w p q u v l M : Fin n} {k form : Bool}

variable {G : HF.Formula 1} {Λ : List (HF.Formula 0)}

open Search.Reflection.Operation.Forward.Joint (adjoinF)

/-- Every body is supplied by the register file. Only the surrounding
syntax of each axiom and the two filtering predicates are fixed. -/
theorem allRules (available : Available G Λ) (paid : adjoinF ∈ Λ)
    (term : Term.law ∈ Λ) (sep : RawSeparate.sepF sepFilter ∈ Λ)
    (coll : RawSeparate.sepF Coll.H ∈ Λ) : Rules G Λ :=
  ⟨base,atoms term,binary,quant paid,separationClause paid sep,
    collectionClause available paid coll,close⟩

end Q5Bounds.Frontend.SetProof.Prepared.Tag.Scheme
end
