import Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseSupport

/-! # Support at the history cutoff

The head conditions themselves supply the selectors. A mixed row has a
coordinate strictly above the head, so the selector fits below that
coordinate even when its stage is the head itself. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five.Mixing
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open Q5Bounds.Frontend.SetProof.Order
open Order.Compose
open Force (Pf)
variable {n : Nat} {Γ : List (HF.Formula n)} {B D η δ M V H e : Fin n}

theorem mixedRawAt (laws : Joint.Ordinals.Inputs Γ)
    (src : Pf Γ (Pin.carrier B η) 48) (dst : Pf Γ (Pin.carrier D δ) 48)
    (h : Pf Γ (spec M V H B D η e) 0)
    (old : Hit Γ (raw H) 72) (c : Common Γ B D η e) :
    Pf Γ (raw M) (2^241) :=
  mixedRaw (s:=η) (δ:=δ) ⟨laws,src,dst,.inr rfl⟩ h old c

end Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five.Mixing
end
