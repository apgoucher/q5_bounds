import Q5Bounds.Q5.Lower.Frontend.CodeRowLimitedTree

/-! # Consuming two parsed expressions in the compiled test -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Calc
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open CodeInduction DecoderArithmetic
open Source.Forcing.Arithmetic.Test (pairF)
open AddSeed (Pf get ap pad extra)
open SetArithmetic (rename Slots)
open GraphKit (depth depth_and depth_ex depth_rename)
open MatrixEval (Arg E shift P)
open MatrixEval.Limited (bound wks top prev graph exLt cap)
open Item1SchemaChallenge (sig)
open Item1IntrinsicQuantified (N)
open Search.Reflection (valueAt)
open MP.Witness.Reach (Base)
open Trail (Fits)
open private Search.Reflection.reindex from Q5Bounds.Q5.Lower.Frontend.CodeSearchTermRename
open private LaverWA0.SetArithmetic.Slots.up from Q5Bounds.Theory.Arithmetic
open private Line.rename_ex Line.rename_and Line.rename_number Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
local notation "S" => ArithmeticPath.canonical
variable {B : SortContext sig} {n m d e : Nat} {Γ : List (HF.Formula n)}
  {s : Slots B [] m} {ρ : Nat → Arg B} {f : Fin m → Fin n}
  {x y z : Fin n} {a b : E} {j k : Nat}

variable {t : Trail.Stage B m}

theorem Tree.checkEq (A : Base Γ) (l : Tree Γ t.slots f t.reg a x j)
    (r : Tree Γ t.slots f t.reg b y k) (u : Pf Γ (.eq x y) 48)
    (hj : j ≤ 10) (hk : k ≤ 10) :
    Fits Γ (t.view f (.eq a b)) (2^230) := by
  have c := (l.value A hj).equal ((r.push x).value A hk) A.facts.data.basis.env u
  change Fits Γ (test t.slots f (MatrixEval.Limited.compareAt t.reg a b false)) _
  exact c.pad (by unfold cost;omega)

theorem Tree.checkLess (A : Base Γ) (l : Tree Γ t.slots f t.reg a x j)
    (r : Tree Γ t.slots f t.reg b y k) (u : Pf Γ (.mem x y) 48)
    (hj : j ≤ 10) (hk : k ≤ 10) :
    Fits Γ (t.view f (.lt a b)) (2^230) := by
  have c := (l.value A hj).less ((r.push x).value A hk) A u
  change Fits Γ (test t.slots f (MatrixEval.Limited.compareAt t.reg a b true)) _
  exact c.pad (by unfold cost;omega)

theorem Tree.checkVar (A : Base Γ)
    (h : ∃ i, t.reg j = .bvar i ∧ f (t.slots.bound i) = x)
    (nx : Pf Γ (number x) 512)
    (r : Tree Γ t.slots f t.reg b x k) (hk : k ≤ 10) :
    Fits Γ (t.view f (.eq (.var j) b)) (2^230) :=
  Tree.checkEq (j:=0) A (.reg h nx) r (pad (A.facts.data.basis.env.refl x) (by decide))
    (by decide) hk

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Calc
end
