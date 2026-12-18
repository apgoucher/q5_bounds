import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericQuantMeaningChildren
import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericAssignReal
import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericLessBound

/-! # Both bounded quantifiers on the actual numerical assignment

The bound was evaluated at two dummy heads. Rebase that graph for
the comparison, then extend the assignment once with the real head
when invoking the signed body clause.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open Strong (Pf carry)
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open Row.MP (numMap)
open Row.MP.Tag (mapLit)
open private Line.rename_plus from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n : Nat} {Γ : List (HF.Formula n)}
  {N N' H a u t i x y z o p σ A S h c r : Fin n}
  {G : HF.Formula 1} {s : Fin 6 → Fin n} {Λ : List (HF.Formula 0)}
attribute [local irreducible] combined Rest.rest Assigned emission

theorem binderAnswer (site : GrammarSite Γ G s Λ A H S)
    (fees : ∀ m, RawSeparate.sepF (Arithmetic.clause m) ∈ Λ) (all : Bool)
    (code : BindCode Γ all x y c) (live : Pf Γ (.mem σ (s 2)) 0)
    (nN : Pf Γ (number N) 0) (nz : Pf Γ (number z) 0) (_nx : Pf Γ (number x) 0)
    (ny : Pf Γ (number y) 0) (nc : Pf Γ (number c) 0)
    (na : Pf Γ (number a) 0) (no : Pf Γ (number o) 0) (nN' : Pf Γ (number N') 0)
    (zero : Pf Γ (numeralF z 0) 0) (two : Pf Γ (numeralF t 2) 0)
    (one : Pf Γ (numeralF i 1) 0) (sum : Pf Γ (plus N i N') 0)
    (asn : Pf Γ (Assigned (combined Rest.rest) (s 4) σ N z a) 0)
    (source : Pf Γ (entryF 1 S N' z y) 0)
    (row : Pf Γ (entryF 1 H z c p) 0)
    (pr₁ : Pf Γ (pairF z a r) 0) (pr₂ : Pf Γ (pairF z r h) 0)
    (nu : Pf Γ (number u) 0) (term : Pf Γ (CanHit (combined Rest.rest) 0 x h u) 0)
    (emiss : Pf Γ (emission H (s 2) (s 4) (s 3) σ N t x u) 0) :
    Pf Γ (signed (combined Rest.rest) (s 2) (s 3) c p σ a o) (2^238+2^236) := by
  refine answerAtBound site all code live nz ny nc na no nN' zero one source row
    pr₁ pr₂ nu term ?_ ?_
  · intro m Δ f e j v τ nj nv pr lj lτ ord
    have asn' := carry e asn
    have next := carry e sum
    rw [assignedMap] at asn'
    rw [Line.rename_plus] at next
    have result := realHead (σ:=f σ) (N:=f N) (N':=f N') (i:=j) (r:=v)
      (site.map e) (carry e live) lj ord lτ (numMap e nN) (numMap e nz)
      nj (numMap e na) (numMap e nN') nv (mapLit e zero) (mapLit e one) next pr asn'
    exact result
  · intro m Δ f e j τ z' o' w l h nj lj lτ ord zero' one' vr less rowL
    have src := carry e emiss
    rw [emissionMap] at src
    have result := lessBound (σ:=f σ) (i:=j) (τ:=τ) (N:=f N) (u:=f u)
      (site.book.map e) site.add site.paid (site.fixed.map e) fees
      (carry e live) lj ord lτ (numMap e nN) nj (numMap e nu) (mapLit e two) src
      zero' one' vr (mapLit e zero) less rowL
    exact result

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
end
