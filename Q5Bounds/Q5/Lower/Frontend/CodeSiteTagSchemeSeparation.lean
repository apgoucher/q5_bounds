import Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemeLive
import Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemeSepLaw

/-! # Verification of an arbitrary Separation instance -/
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
variable {X R Y W Z σ : Fin n} {G : HF.Formula 1} {S : Fin 6 → Fin n}
  {Λ : List (HF.Formula 0)} {l : Nat} {ρ : Fin l → Fin n}
open GuardRewrite (Bi)
open Row.Propositional (law combine)
open MatrixEval.RejectPath (Pattern)
open MatrixEval.RejectPath.TheoryCode (memAt allAt someAt)
open MatrixEval (op)
open Search.Reflection.Operation.Forward.Joint (adjoinF)
open Probe.Logic (Read)
attribute [local instance] instCodingPattern

theorem separationSemantic (paid : adjoinF ∈ Λ) (sep : RawSeparate.sepF sepFilter ∈ Λ) :
    Semantic G Λ false := by
  apply semanticOfOuter
  intro n Γ S z p q s x X a B M ls lx rx lX na read
  change Read Γ p q p q (someAt (allAt sepLine)) a at read
  refine pad (withSeparation (p:=p) (d:=2^237+90000) B sep lX lx
    (by rw [satDepth]; decide) ?_) (by decide)
  intro m Δ f i b lb w
  rw [satMap]
  refine pad (underSome (d:=2^237+40000) (B.map i) (carry i lX) (MP.numMap i na)
    (read.map i) lb ?_) (by decide)
  intro l Θ g j t c rt lt nc rc
  refine pad (underAll (d:=2^237) ((B.map i).map j) lt nc rc ?_) (by decide)
  intro k Ξ h u y v a' ly ry lv na' ra'
  have e := Force.comp i (Force.comp j u)
  have T := B.map e
  have m' := M.map e
  have r := carry e rx
  have t' := carry u rt
  rw [Order.renameOrdered] at r t'
  have stack := stackThree (carry e ls) (carry e lx) r (carry e lX) (carry (Force.comp j u) lb)
    t' (carry u lt) ly ry
  have step := (w.map (Force.comp j u)).law T paid m'.nz m'.zero m'.step ly t' ry
  exact pad (atSepLine T paid lv stack na' ra' step) (by decide)

theorem separationClause (paid : adjoinF ∈ Λ) (sep : RawSeparate.sepF sepFilter ∈ Λ) :
    Clause G Λ sepTest := Semantic.sep (separationSemantic paid sep)

end Q5Bounds.Frontend.SetProof.Prepared.Tag.Scheme
end
