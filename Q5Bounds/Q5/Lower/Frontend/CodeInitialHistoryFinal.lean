import Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryOrigin
import Q5Bounds.Q5.Lower.Frontend.CodeInitialListingGraphOnto

/-! # Path reflection from the image of the old range

The enumeration is constructed at a coordinate above the old range.
The input graph supplies only the image, its containment in the new
range and the answer to shorter histories. All costs for the listing
and its ordinal are paid here. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName.Enumeration
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CutoffCompactness ScopeCalculus MoveLive
open CodeInduction
open CodeInduction.Quot
open SetArithmetic (three)
open GraphKit (depth depth_rename)
open GraphKit.Premise (atIndex)
open Force (Site Pf K pad comp carry carryValid checkAt edge)
open GroundRules (Ready Rule)
open Source.Forcing.Realize.Critical
open HeadForcing.Dependent.Transition
open Q5Bounds.Theory (ordinalFormula)
open DC.First (tr)

variable {n m : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {Φ : List (HF.Formula 7)}
  {w : Site n} {q η t B Y X F S σ p : Fin n}

theorem indexLaw : IndexLaw := by
  intro n Γ w S σ Y E F l M x v tab C Z co lt ck vv ord ix src
  exact Coverage.indexed C ck (tab.onto C Z co lt ck vv (src.origin Z ord ix))

theorem ofImage (s : Shared Φ) (cost : ∀ p ∈ Φ, price p ≤ K)
    (len : Φ.length ≤ 2^232) (stable : Stable Φ) (a : Image Φ) : DC.Exclusion :=
  provided s cost len stable (enumerateImage indexLaw a)

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName.Enumeration
end
