import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicStage
import Q5Bounds.Q5.Lower.Frontend.CodeRowPropConvert

/-! # A pattern read at the actual addresses of a proof row

The four metavariables keep their register addresses. An internal
pair has numerical children and a pair equation available in the
current sequent. The addresses need not be distinct.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open CodeInduction
open Source.Forcing.Arithmetic.Test (numeralF)
open MatrixEval (P E)
open MatrixEval.RejectPath (Pattern)
open MP.Witness.Reach (Base)
open Strong (Pf get extra carry pad ap)
open Trail (Fits Stage)
open SetArithmetic (rename)
open GraphKit (depth depth_and)
open Item1SchemaChallenge (sig)
open private Line.rename_num from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e i j : Nat} {Γ : List (HF.Formula n)} {B : SortContext sig}
    {s : Stage B m} {f : Fin m → Fin n} {U k : Fin n}
    {p q : HF.Formula n}

open Source.Forcing.Arithmetic.Test (pairF)

inductive Read (Γ : List (HF.Formula n)) (X Y Z W : Fin n) : Pattern → Fin n → Prop
  | x : Read Γ X Y Z W .x X
  | y : Read Γ X Y Z W .y Y
  | z : Read Γ X Y Z W .z Z
  | w : Read Γ X Y Z W .w W
  | lit {a : Fin n} {i : Nat} (tag : Pf Γ (numeralF a i) 0) : Read Γ X Y Z W (.lit i) a
  | pair {a b c : Fin n} {l r : Pattern}
      (na : Pf Γ (number a) 0) (nb : Pf Γ (number b) 0)
      (eq : Pf Γ (pairF a b c) 0) (left : Read Γ X Y Z W l a) (right : Read Γ X Y Z W r b) :
      Read Γ X Y Z W (.node l r) c

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic
end
