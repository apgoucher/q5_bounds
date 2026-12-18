import Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemePatternBase
import Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemeStamp

/-! # The semantic inputs to the two fixed axiom scans

The relation is certified at zero binder depth. Only the Collection
case reads the second occurrence from register 17.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Tag.Scheme
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction Row Row.Rejection
open Strong (Pf)
open Source.Forcing.Arithmetic.Test (numeralF)

def Semantic (G : HF.Formula 1) (Λ : List (HF.Formula 0)) (k : Bool) : Prop :=
  ∀ {n : Nat} {Γ : List (HF.Formula n)} {S : Fin 6 → Fin n} {z p q x : Fin n},
    Supplied Γ G S Λ → Pf Γ (number z) 0 → Pf Γ (numeralF z 0) 0 →
    Pf Γ (number p) 0 → Pf Γ (number q) 0 → Pf Γ (number x) 0 →
    Probe.Logic.Read Γ p q p q (wrapped k) x →
    Pf Γ (body k (S 2) (S 4) (S 3) z p (if k then q else p)) 120 →
    Pf Γ (valid (S 2) (S 3) x) (2^239)

end Q5Bounds.Frontend.SetProof.Prepared.Tag.Scheme
end
