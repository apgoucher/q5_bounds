import Q5Bounds.Q5.Lower.Frontend.CodeRowTrailComparisons
import Q5Bounds.Q5.Lower.Frontend.CodeRowLimitedTreeCheck

/-! # Positive register tests for a pair and a nested pair

Use the same tree of pair comparisons as the local rejection test.
The source row supplies each internal address through a product graph.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Trail
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open CodeInduction DecoderArithmetic
open MatrixEval (Arg P E)
open MatrixEval.Limited (wks)
open Item1SchemaChallenge (sig)
open Item1IntrinsicQuantified (N)
open SetArithmetic (Slots)
open MP.Witness.Reach (Base)
open Source.Forcing.Arithmetic.Test (pairF)
open Probe.Calc (Tree)
open Q5Bounds.Frontend.SetProof.Row.Rejection.Flag (Register)
open AddSeed (Pf get pad)
variable {n m : Nat} {Γ : List (HF.Formula n)} {B : SortContext sig}
    {s : Slots B [] m} {f : Fin m → Fin n} {ρ : Nat → Arg B}
    {x y z t h : Fin n} {a b c j : Nat}

def double (c j a b : Nat) : P :=
  .eq (.var c) (.bin .pair (.var j) (.bin .pair (.var a) (.var b)))

variable {u : Stage B m}

theorem readOne (A : Base Γ) (ready : Prepared u)
    (result : Register u f c z) (l : Register u f a x) (r : Register u f b y)
    (nx : Pf Γ (number x) 0) (ny : Pf Γ (number y) 0) (nz : Pf Γ (number z) 0)
    (p : Pf Γ (pairF x y z) 0) :
    Strong.Pf Γ (u.view f (single c a b)) (2^232) := by
  have v : Tree Γ u.slots f u.reg (.bin .pair (.var a) (.var b)) z 1 :=
    .node (pad nz (by decide)) (pad p (by decide))
      (.reg l (pad nx (by decide))) (.reg r (pad ny (by decide)))
  have eq := Tree.checkVar (t:=u) (j:=c) A result (pad nz (by decide)) v (by decide)
  have small := (ready.bound f (single c a b)).trans
    (show 1000 + 400 * Line.ScreenDepth.cost (single c a b) ≤ 2^245 from of_decide_eq_true rfl)
  exact Strong.pad (eq small) (by decide)

theorem readTwo (A : Base Γ) (ready : Prepared u)
    (result : Register u f c z) (l : Register u f j h)
    (r : Register u f a x) (w : Register u f b y)
    (nh : Pf Γ (number h) 0) (nx : Pf Γ (number x) 0) (ny : Pf Γ (number y) 0)
    (nt : Pf Γ (number t) 0) (nz : Pf Γ (number z) 0)
    (inner : Pf Γ (pairF x y t) 0) (outer : Pf Γ (pairF h t z) 0) :
    Strong.Pf Γ (u.view f (double c j a b)) (2^232) := by
  have v : Tree Γ u.slots f u.reg
      (.bin .pair (.var j) (.bin .pair (.var a) (.var b))) z 2 :=
    .node (pad nz (by decide)) (pad outer (by decide)) (.reg l (pad nh (by decide)))
      (.node (pad nt (by decide)) (pad inner (by decide))
        (.reg r (pad nx (by decide))) (.reg w (pad ny (by decide))))
  have eq := Tree.checkVar (t:=u) (j:=c) A result (pad nz (by decide)) v (by decide)
  have small := (ready.bound f (double c j a b)).trans
    (show 1000 + 400 * Line.ScreenDepth.cost (double c j a b) ≤ 2^245 from of_decide_eq_true rfl)
  exact Strong.pad (eq small) (by decide)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Trail
end
