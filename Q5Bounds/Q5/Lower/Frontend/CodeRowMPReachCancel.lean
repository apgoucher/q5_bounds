import Q5Bounds.Q5.Lower.Frontend.CodeRowMPReachCross
import Q5Bounds.Q5.Lower.Frontend.CodeRowMPReachAddress
import Q5Bounds.Q5.Lower.Frontend.CodeRowMPReachModulusOpen
import Q5Bounds.Q5.Lower.Frontend.CodeRowMPReachPull

/-! # Removing an unrelated address from the history product

Open the two moduli and compare their address codes. The same bounds
on the two addresses supply the divisor of the common multiple. Close
the quotient at the original modulus, then discharge the row hypotheses.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.MP.Witness.Reach.Pure
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing Source.Forcing.Arithmetic.Test
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename depth_ex)
open AddSeed (Pf ap get extra pad raise)
open DecoderArithmetic
open Values (carry room fit bind closedMap)
open DecoderLookup (mpTest mpAssoc mpDist)
open Source.Forcing.Arithmetic (prodF)
open private Line.rename_ex Line.rename_and Line.rename_comp Line.rename_number Line.rename_num
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open DecoderArithmetic (Build done)

open Definable (pairAt reach)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {p q : HF.Formula n} {a b i j x y z t l r M u v w X B D s O : Fin n}

open private DecoderArithmetic.Path.boundMap DecoderArithmetic.Path.multipleMap
  from Q5Bounds.Q5.Lower.Frontend.CodeDecoderReachOpen

theorem cancel : Cancel := by
  intro n Γ a y M D B x v w l A ha hy dx bv nx nv nl _ _ _ multi al yl ne
  apply closeDiv A ha
  refine openModulus (Q:=Div D v) (d:=2^232+2^231+10000) A ha
    ((divSizeSmall ..).trans (by decide)) ?_
  intro n₁ Δ f k i s z ai m
  rw [divRename]
  have hy' := carry k hy
  rw [modulusMap] at hy'
  refine openModulus (Q:=Div (f D) (f v)) (d:=2^232+2^231) (A.map k) hy'
    ((divSizeSmall ..).trans (by decide)) ?_
  intro n₂ Θ g j b t u yb m'
  rw [divRename]
  have h := Force.comp k j
  have ai' := carry j ai
  rw [addressMap] at ai'
  have al' := carry h al
  have yl' := carry h yl
  have multi' := carry h multi
  rw [DecoderArithmetic.Path.boundMap] at al' yl'
  rw [DecoderArithmetic.Path.multipleMap] at multi'
  have E := A.map h
  have low := addrBound E ai' al'
  have high := addrBound E yb yl'
  have ne' := addrNe E ai' yb (carry h ne)
  have dx' := Unpair.prodMap h dx
  have bv' := Unpair.prodMap h bv
  have nv' := Values.num h nv
  exact other cross E (m.map j) m' multi' (pad (Values.num h nl) (by decide))
    (pad (Values.num h nx) (by decide)) (pad nv' (by decide))
    dx' bv' low high ne'

end Q5Bounds.Frontend.SetProof.Row.MP.Witness.Reach.Pure
namespace Q5Bounds.Frontend.SetProof.Row.MP.Witness.Reach

theorem pull : Pull := pullOfCancel Pure.cancel

theorem extendHistory : Extend := Grow.fromPull pull

end Q5Bounds.Frontend.SetProof.Row.MP.Witness.Reach
end
