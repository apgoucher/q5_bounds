import Q5Bounds.Q5.Lower.Frontend.CodeRowFlagIndex
import Q5Bounds.Q5.Lower.Frontend.CodeRowFlagProduct
/-! # Numerical rows of the flag product -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Flag
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction DecoderArithmetic
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open MP.Witness.Reach (Base)
open MP.Witness.Reach.Grow (small)
open Strong (Pf pad get extra carry)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open private Line.rename_pair Line.rename_num Line.rename_number Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d h : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {x y a l o i j p t z : Fin n} {Q : HF.Formula n}

open Source.Forcing.Arithmetic (prodF)
open MP.Witness.Reach.Pure (modulus modulusMap)
open private Line.rename_and Line.rename_prod Line.rename_plus
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {M q D s v u w : Fin n}

structure ValueRows (Γ : List (HF.Formula n)) (a M q D o i j p t z s v u w x : Fin n) : Prop where
  idx : IndexRows Γ a s o i j p t z
  nM : Pf Γ (number M) 0
  nq : Pf Γ (number q) 0
  nD : Pf Γ (number D) 0
  nv : Pf Γ (number v) 0
  nu : Pf Γ (number u) 0
  nw : Pf Γ (number w) 0
  nx : Pf Γ (number x) 0
  one : Pf Γ (numeralF x 1) 0
  sz : Pf Γ (plus z x s) 0
  ms : Pf Γ (prodF M s v) 0
  sv : Pf Γ (plus v x u) 0
  qm : Pf Γ (prodF q u w) 0
  sw : Pf Γ (plus w x D) 0

end Q5Bounds.Frontend.SetProof.Row.Rejection.Flag
end
