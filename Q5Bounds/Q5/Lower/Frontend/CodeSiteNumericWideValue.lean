import Q5Bounds.Q5.Lower.Frontend.CodeRowLimitedGraphPair
import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericScanSize

/-! # Positive comparisons at the numerical scanner's full height

The ceiling certificate travels with each operand. Only the graph of
the polynomial guard grows with the expression. The proof height is
the larger of the two child heights plus a constant at every node.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Calc
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open CodeInduction DecoderArithmetic
open Source.Forcing.Arithmetic (prodF)
open Source.Forcing.Arithmetic.Test (pairF)
open AddSeed (Pf get ap pad extra)
open SetArithmetic (rename Slots)
open GraphKit (depth depth_and depth_ex depth_rename)
open MatrixEval (Arg E shift Op)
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
  {x y z : Fin n} {a b : E}

open MatrixEval.Limited (operation)

open private sameRead testBvar
  from Q5Bounds.Q5.Lower.Frontend.CodeRowLimitedCompare
variable {j k : Nat}

theorem Tree.value320 (A : Base Γ) (h : Tree Γ s f ρ a x k) (hk : k ≤ 320) :
    ScanValue Γ s f ρ a x (cost k) := by
  induction k generalizing B m x a with
  | zero => exact ScanValue.small (h.value A (by decide)) le_rfl
  | succ k ih =>
    cases h with
    | lit nx hj v => exact ScanValue.small (Value.literal A hj nx v) (by unfold cost;omega)
    | reg h nx =>
      obtain ⟨i,e,g⟩ := h
      exact ScanValue.small (Value.register A _ i e g nx) (by unfold cost;omega)
    | @binary y z _ u v _ o nx eq l r =>
      have small := Prepared.Comparison.Root.ScanSize.ceiling (Tree.binary nx eq l r) hk
      have left := ih (l.push x) (by omega)
      have right := ih ((r.push x).push y) (by omega)
      have v := ScanValue.fromRow o A nx eq left right small
      exact ⟨nx,v.size,pad v.guard (by unfold cost;omega),v.body.pad (by unfold cost;omega)⟩

theorem ScanValue.equal (l : ScanValue Γ s f ρ a x d)
    (r : ScanValue Γ s.bind (Fin.cases x f) (wks ρ) b y e)
    (E : AddSeed.Env Γ) (eq : Pf Γ (.eq x y) 48) :
    Fits Γ (test s f (MatrixEval.Limited.compareAt ρ a b false))
      (max 512 (max d e)+168) := by
  have t : Fits Γ (test s.bind.bind (Fin.cases y (Fin.cases x f))
      (.equal prev top)) 84 := by
    rw [MatrixEval.Limited.prev,MatrixEval.Limited.top,testBvar]
    exact sameRead E eq
  exact (l.into (r.into t)).pad (by omega)

theorem ScanValue.less (l : ScanValue Γ s f ρ a x d)
    (r : ScanValue Γ s.bind (Fin.cases x f) (wks ρ) b y e)
    (A : Base Γ) (lt : Pf Γ (.mem x y) 48) :
    Fits Γ (test s f (MatrixEval.Limited.compareAt ρ a b true))
      (max (2^220) (max d e)+168) := by
  have t : Fits Γ (test s.bind.bind (Fin.cases y (Fin.cases x f))
      (RawEndpoint.lt prev top)) (2^220) := by
    rw [test,MatrixEval.Limited.prev,MatrixEval.Limited.top,Probe.less,ltAtMap]
    exact Trail.done ((ltFrom A.facts l.num r.num lt).enlarge (by decide) le_rfl)
  exact (l.into (r.into t)).pad (by omega)

variable {t : Trail.Stage B m}

theorem Tree.checkEq320 (A : Base Γ) (l : Tree Γ t.slots f t.reg a x j)
    (r : Tree Γ t.slots f t.reg b y k) (u : Pf Γ (.eq x y) 48)
    (hj : j ≤ 320) (hk : k ≤ 320) :
    Fits Γ (t.view f (.eq a b)) (2^230) := by
  have c := (l.value320 A hj).equal ((r.push x).value320 A hk) A.facts.data.basis.env u
  change Fits Γ (test t.slots f (MatrixEval.Limited.compareAt t.reg a b false)) _
  exact c.pad (by unfold cost;omega)

theorem Tree.checkLt320 (A : Base Γ) (l : Tree Γ t.slots f t.reg a x j)
    (r : Tree Γ t.slots f t.reg b y k) (u : Pf Γ (.mem x y) 48)
    (hj : j ≤ 320) (hk : k ≤ 320) :
    Fits Γ (t.view f (.lt a b)) (2^230) := by
  have c := (l.value320 A hj).less ((r.push x).value320 A hk) A u
  change Fits Γ (test t.slots f (MatrixEval.Limited.compareAt t.reg a b true)) _
  exact c.pad (by unfold cost;omega)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Calc
end
