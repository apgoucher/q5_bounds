import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericLessCode

/-! # The two bounded quantifier codes with independent numeral witnesses -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open SetArithmetic (rename three)
open Strong (Pf K pad carry ap get extra)
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open GraphKit (depth)
open Search.Reflection.Operation.Forward.Joint (adjoinF)
open Row.MP.Tag (mapLit mapPair)
open Row.Rejection.Trail (Fits done)
open private Line.rename_num Line.rename_pair Line.rename_ex Line.rename_and
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {g : Fin n → Fin m} {a b u w x x' y z z' o i i' r t W A : Fin n}
  {G : HF.Formula 1} {s : Fin 6 → Fin n} {Λ : List (HF.Formula 0)}
  {every v : Bool}
attribute [local irreducible] combined Rest.rest

/-- The less-than subtree has its own numeral witnesses. The outer
zeroes, the variable index and the quantifier label can also be chosen
independently when reading a grammar instance. -/
def BindCode (Γ : List (HF.Formula n)) (every : Bool) (x y a : Fin n) :=
  ∃ t z k z' i r l p q b,
    Pf Γ (numeralF t (if every then 9 else 10)) 0 ∧
    Pf Γ (numeralF z 0) 0 ∧
    Pf Γ (numeralF k (if every then 7 else 5)) 0 ∧
    Pf Γ (numeralF z' 0) 0 ∧
    Pf Γ (numeralF i 1) 0 ∧
    Pf Γ (pairF z' i r) 0 ∧
    LessCode Γ r x l ∧
    Pf Γ (pairF l y p) 0 ∧
    Pf Γ (pairF k p q) 0 ∧
    Pf Γ (pairF z q b) 0 ∧
    Pf Γ (pairF t b a) 0

theorem BindCode.map (code : BindCode Γ every x y a) (h : Force.extend g Γ Δ) :
    BindCode Δ every (g x) (g y) (g a) := by
  obtain ⟨t,z,k,z',i,r,l,p,q,b,tag,zero,op,zero',one,vr,less,args,body,sort,root⟩ := code
  exact ⟨g t,g z,g k,g z',g i,g r,g l,g p,g q,g b,mapLit h tag,mapLit h zero,mapLit h op,
    mapLit h zero',mapLit h one,mapPair h vr,less.map h,mapPair h args,mapPair h body,
    mapPair h sort,mapPair h root⟩

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
end
