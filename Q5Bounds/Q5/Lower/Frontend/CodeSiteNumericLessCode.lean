import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericEmitInitial

/-! # The thirteen pairing equations of the strict order guard -/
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
open Least (someIn)
open Row.MP (sat satMap satDepth)
open Row.MP.Witness.Reach (Base)
open Row.MP.Tag (mapPair mapLit)
open GraphKit (depth_and depth_ex)
open GuardRewrite (Bi)
open private Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {Q : HF.Formula n}

open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open private Row.MP.parts from Q5Bounds.Q5.Lower.Frontend.CodeRowMPInversion
open private Least.liveNum from Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericLeastGuardDrop
open private withTrackAt from Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericVariableTracked
variable {w' N' σ' i' : Fin n}
def LessCode (Γ : List (HF.Formula n)) (x y v : Fin n) :=
  ∃ z o two three ten h i j k l m p q r s t u,
    Pf Γ (numeralF z 0) 0 ∧
    Pf Γ (numeralF o 1) 0 ∧
    Pf Γ (numeralF two 2) 0 ∧
    Pf Γ (numeralF three 3) 0 ∧
    Pf Γ (numeralF ten 10) 0 ∧
    Pf Γ (pairF z z h) 0 ∧
    Pf Γ (pairF h z i) 0 ∧
    Pf Γ (pairF o i j) 0 ∧
    Pf Γ (pairF two j k) 0 ∧
    Pf Γ (pairF k z l) 0 ∧
    Pf Γ (pairF x l m) 0 ∧
    Pf Γ (pairF two m p) 0 ∧
    Pf Γ (pairF two p q) 0 ∧
    Pf Γ (pairF q y r) 0 ∧
    Pf Γ (pairF z r s) 0 ∧
    Pf Γ (pairF three s t) 0 ∧
    Pf Γ (pairF z t u) 0 ∧
    Pf Γ (pairF ten u v) 0

theorem LessCode.map (v₀ : LessCode Γ x y v) (e : Force.extend g Γ Δ) :
    LessCode Δ (g x) (g y) (g v) := by
  obtain ⟨z,o,two,three,ten,h,i,j,k,l,m,p,q,r,s,t,u,z0,o1,t2,t3,t10,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13⟩ := v₀
  exact ⟨g z,g o,g two,g three,g ten,g h,g i,g j,g k,g l,g m,g p,g q,g r,g s,g t,g u,
    mapLit e z0,mapLit e o1,mapLit e t2,mapLit e t3,mapLit e t10,
    mapPair e a1,mapPair e a2,mapPair e a3,mapPair e a4,mapPair e a5,mapPair e a6,
    mapPair e a7,mapPair e a8,mapPair e a9,mapPair e a10,mapPair e a11,mapPair e a12,mapPair e a13⟩

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
end
