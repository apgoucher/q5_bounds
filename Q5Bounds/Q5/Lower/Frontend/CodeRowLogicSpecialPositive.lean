import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicSpecialDiv

/-! # Multiplying by a successor preserves positivity -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Finite
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction DecoderArithmetic
open MP.Witness.Reach (Base)
open MP.Witness.Reach.Pure
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open AddSeed (Pf pad get ap extra)
open Values (fit room carry)
open Source.Forcing.Arithmetic (prodF)
open private Line.rename_ex Line.rename_and Line.rename_comp Line.rename_number
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {p q : HF.Formula n}
    {D B M T l i j x y z a b r s u v w k : Fin n}

open private MP.Witness.Reach.Pure.rightNumber from Q5Bounds.Q5.Lower.Frontend.CodeRowMPReachRemove

theorem positive (A : Base Γ) (ni : Pf Γ (number i) 512) (s : Pf Γ (successor i j) 24)
    (w : Pf Γ (prodF j M v) 0) (p : Pf Γ (.mem z M) 0) : Pf Γ (.mem z v) (2^227) := by
  have F := A.facts
  have n := MP.Witness.Reach.Pure.rightNumber w
  have t := Commutative.bound F.data F.compare F.left F.addInd F.ind F.difference n ni
    (pad s (by decide)) (pad w (by decide))
  exact pad (MP.Strict.strictWeak F n (Commutative.mulNumber (pad w (by decide))) p t)
    (by decide)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Finite
end
