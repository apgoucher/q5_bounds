import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericGateSquare
import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericEmitRequests

/-! # Addition and multiplication codes in the numerical scan -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open SetArithmetic (rename three)
open Strong (Pf K pad carry ap get extra)
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open GraphKit (depth depth_rename)
open Search.Reflection.Operation.Forward.Joint (adjoinF)
open Row.Rejection.Trail (Fits done)
open private Line.rename_plus Line.rename_number Line.rename_num Line.rename_pair Line.rename_ex Line.rename_and
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e k : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {g : Fin n → Fin m} {a u v w t i j x y z o r W N H D A R U T p b c σ τ τ' h j' r' z' u' : Fin n}
  {G : HF.Formula 1} {s : Fin 6 → Fin n} {Λ : List (HF.Formula 0)}
attribute [local irreducible] combined Rest.rest

open Row.MP (sat satMap satDepth)
open Row.MP.Witness.Reach (Base)
open Row.MP.Tag (mapPair mapLit)
open GraphKit (depth_and depth_ex)
open GuardRewrite (Bi)
open private Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {Q : HF.Formula n}

open MatrixEval (E)
open Q5Bounds.Choice.Relativize (rel)
open SetArithmetic (two)
open private MatrixEval.RejectRoot.Numeric.Emit.pure
  MatrixEval.RejectRoot.Numeric.Emit.neg MatrixEval.RejectRoot.Numeric.Emit.ex
  MatrixEval.RejectRoot.Numeric.Emit.conj from Q5Bounds.Q5.Lower.RootMatch
variable {η : Nat → Fin n} {α β : E} {P : HF.Formula n} {p' h' : Fin n}
variable {l r₁ w₁ o₁ h₁ r₂ w₂ o₂ h₂ τ₁ τ₂ : Fin n} {mul : Bool}

structure DoubleCode (Γ : List (HF.Formula n)) (mul : Bool) (x y l z o t a b c : Fin n) : Prop where
  zero : Pf Γ (numeralF z 0) 0
  op : Pf Γ (numeralF o (Index.Emit.doubleTag mul)) 0
  two : Pf Γ (numeralF t 2) 0
  first : Pf Γ (pairF y z a) 0
  second : Pf Γ (pairF x a b) 0
  third : Pf Γ (pairF o b c) 0
  code : Pf Γ (pairF t c l) 0

theorem DoubleCode.map (h : DoubleCode Γ mul x y l z o t a b c) (i : Force.extend g Γ Δ) :
    DoubleCode Δ mul (g x) (g y) (g l) (g z) (g o) (g t) (g a) (g b) (g c) :=
  ⟨mapLit i h.zero,mapLit i h.op,mapLit i h.two,mapPair i h.first,
   mapPair i h.second,mapPair i h.third,mapPair i h.code⟩

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
end
