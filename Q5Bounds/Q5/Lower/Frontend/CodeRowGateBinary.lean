import Q5Bounds.Q5.Lower.Frontend.CodeRowGateDecode
import Q5Bounds.Q5.Lower.Frontend.CodeRowGatePositiveLaw

/-! # The binary satisfaction equation at every live assignment -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Gate
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open Source.Forcing.Arithmetic.Test (numeralF pairF)
open Strong (Pf get extra)
open MP (sat)
open MP.Witness.Reach (Base)
open HistoryAgreement.Graph (Ground)
open Propositional (law combine)

variable {n : Nat} {Γ : List (HF.Formula n)} {U D a x y t r σ : Fin n}

theorem binaryShort (op : Nat) (hop : op ∈ [5,6,7,8]) (A : Base Γ) (G : Ground Γ U)
    (live : Pf Γ (.mem σ U) 8192) (na : Pf Γ (number a) 512)
    (nx : Pf Γ (number x) 512) (ny : Pf Γ (number y) 512)
    (tag : Pf Γ (numeralF t op) 0) (outer : Pf Γ (pairF t r a) 0)
    (inner : Pf Γ (pairF x y r) 0) :
    Pf Γ (law (sat U D a σ) (combine op (sat U D x σ) (sat U D y σ))) (2^232+2048) := by
  let p := combine op (sat U D x σ) (sat U D y σ)
  have K := key (D:=D) A G op hop na nx ny tag outer inner
  exact lawOfViewShort G na ((satCombineSize ..).trans (by decide)) (decode K σ)
    (positive (d:=0) (K.map (Force.addContext Γ p)) (extra p live) (get List.mem_cons_self))

theorem binary (op : Nat) (hop : op ∈ [5,6,7,8]) (A : Base Γ) (G : Ground Γ U)
    (live : Pf Γ (.mem σ U) 8192) (na : Pf Γ (number a) 512)
    (nx : Pf Γ (number x) 512) (ny : Pf Γ (number y) 512)
    (tag : Pf Γ (numeralF t op) 0) (outer : Pf Γ (pairF t r a) 0)
    (inner : Pf Γ (pairF x y r) 0) :
    Pf Γ (law (sat U D a σ) (combine op (sat U D x σ) (sat U D y σ))) (2^233) :=
  Strong.pad (binaryShort op hop A G live na nx ny tag outer inner) (by decide)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Gate
end
