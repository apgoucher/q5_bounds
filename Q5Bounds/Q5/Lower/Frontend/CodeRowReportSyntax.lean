import Q5Bounds.Q5.Lower.Frontend.CodeRowReportLt

/-! # Exact expansion of the bounded tag comparison -/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open MatrixEval (P Arg shift)
open MatrixEval.RejectPath
open MatrixEval.Limited (assign top)
open Item1IntrinsicQuantified (N)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename depth_ex)
open private Line.rename_ex Line.rename_and Line.rename_comp Line.rename_number Line.rename_num
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {x y i j u v a b c k l z p q r s t w o L Z X D M h : Fin n}

open DecoderArithmetic
open AddSeed (Pf get ap extra pad K)
open Values (carry room fit)
open Source.Forcing.Arithmetic.Test (numeralF)
open private Line.rename_plus from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private Unpair.plusDepth from Q5Bounds.Q5.Lower.Frontend.CodeDecoderUnpairIntro

open YesMetaZFC.Logic FirstOrder
open Item1SchemaChallenge (sig)
open SetArithmetic (Slots)
open private LaverWA0.SetArithmetic.Slots.up from Q5Bounds.Theory.Arithmetic
open MatrixEval.Limited (numeral)
variable {B : SortContext sig}
local notation "S" => ArithmeticPath.canonical

theorem numGraph (s : Slots B [] n) (x : Fin n) (i : Nat) :
    SetArithmetic.graph S s x (numeral i) = numeralF x i := by
  induction i generalizing n with
  | zero => rw [numeral, SetArithmetic.graph, numeralF]; rfl
  | succ i ih =>
    rw [numeral,MatrixEval.Limited.succ, SetArithmetic.graph,ih,numeralF]
    rfl

theorem varGraph (s : Slots B [] n) (x : Fin n) (i : Variable B N) :
    SetArithmetic.graph S s x (.bvar i) = .eq x (s.bound i) := by
  rw [SetArithmetic.graph]

theorem sucGraph (s : Slots B [] n) (x : Fin n) (i : Variable B N) :
    SetArithmetic.graph S s x (MatrixEval.Limited.succ (.bvar i)) = suc (s.bound i) x := by
  rw [MatrixEval.Limited.succ,SetArithmetic.graph,varGraph]
  rfl

theorem leftGraph (s : Slots B [] n) (x : Fin n) (i j : Variable B N) :
    SetArithmetic.graph S s x (MatrixEval.Limited.plus (.bvar i) (MatrixEval.Limited.succ (.bvar j))) =
    addS (s.bound i) (s.bound j) x := by
  rw [MatrixEval.Limited.plus,SetArithmetic.graph,varGraph,sucGraph]
  rfl

theorem ltExpr (s : Slots B [] n) (i : Variable B N) (t : Arg B) :
    SetArithmetic.formula S s (RawEndpoint.lt (.bvar i) t) =
    cmp (s.bound i) (SetArithmetic.graph S s.bind.up 0 (shift t)) := by
  change SetArithmetic.formula S s (.existsE N (.equal (MatrixEval.Limited.plus
    (.bvar (.there i)) (MatrixEval.Limited.succ (.bvar .here))) (shift t))) = _
  rw [SetArithmetic.formula,SetArithmetic.formula,leftGraph]
  rfl

theorem less (s : Slots B [] n) (i j : Variable B N) :
    SetArithmetic.formula S s (RawEndpoint.lt (.bvar i) (.bvar j)) = ltAt (s.bound i) (s.bound j) := by
  rw [ltExpr]
  change cmp _ (SetArithmetic.graph S _ _ (.bvar (.there j))) = _
  rw [varGraph]
  rfl

def ltSucc (x y : Fin n) := cmp x (suc y.succ.succ 0)
def lt32 (x : Fin n) := cmp x (numeralF 0 32)
def is31 (x : Fin n) := ex (andF (numeralF 0 31) (.eq 0 x.succ))
def same (x y : Fin n) := ex (andF (.eq 0 x.succ) (.eq 0 y.succ))
def checkK (x k : Fin n) := ex (andF (number 0) (andF (ltSucc 0 k.succ)
  (andF (same k.succ 0) (ltAt x.succ 0))))
def tag (k : Fin n) := ex (andF (number 0) (andF (lt32 0)
  (andF (is31 0) (checkK 0 k.succ))))

theorem tagAt (s : Slots B [] n) (i : Variable B N) (l : Arg B) (ρ : Nat → Arg B)
    (h : ρ 7 = .bvar i) : compiled s l ρ badTag = tag (s.bound i) := by
  simp only [compiled,badTag,MatrixEval.Limited.compile,MatrixEval.Limited.compareAt,
    MatrixEval.Limited.exLt,MatrixEval.Limited.bound,MatrixEval.Limited.graph,
    MatrixEval.Limited.wks,MatrixEval.Limited.prev,MatrixEval.Limited.top,h,if_true,SetArithmetic.formula,ltExpr]
  change ex (andF (number 0) (andF
    (cmp 0 (SetArithmetic.graph S s.bind.bind.up 0 (numeral 32)))
    (andF (ex (andF (SetArithmetic.graph S s.bind.up 0 (numeral 31))
      (SetArithmetic.graph S s.bind.up 0 (.bvar .here))))
    (ex (andF (number 0) (andF
      (cmp 0 (SetArithmetic.graph S s.bind.bind.bind.up 0
        (MatrixEval.Limited.succ (.bvar (.there (.there (.there i)))))))
      (andF (ex (andF (SetArithmetic.graph S s.bind.bind.up 0 (.bvar (.there (.there i))))
          (SetArithmetic.graph S s.bind.bind.up 0 (.bvar .here))))
        (cmp 1 (SetArithmetic.graph S s.bind.bind.bind.up 0 (.bvar (.there .here))))))))))) = _
  rw [numGraph,numGraph,varGraph,sucGraph,varGraph,varGraph,varGraph]
  rfl

theorem ltSuccMap (f : Fin n → Fin m) (x y : Fin n) :
    rename f (ltSucc x y) = ltSucc (f x) (f y) := by
  rw [ltSucc,cmp,Line.rename_ex,Line.rename_and,Line.rename_number,Line.rename_ex,
    Line.rename_and,addSMap,sucMap]
  rfl

theorem lt32Map (f : Fin n → Fin m) (x : Fin n) :
    rename f (lt32 x) = lt32 (f x) := by
  rw [lt32,cmp,Line.rename_ex,Line.rename_and,Line.rename_number,Line.rename_ex,
    Line.rename_and,addSMap,Line.rename_num]
  rfl

theorem tagMap (f : Fin n → Fin m) (k : Fin n) :
    rename f (tag k) = tag (f k) := by
  simp only [tag,checkK,is31,same,Line.rename_ex,Line.rename_and,Line.rename_num,
    Line.rename_number,lt32Map,ltSuccMap,ltAtMap]
  rfl

theorem badTagEq (L Z X l D M i h k v : Fin n) :
    bad badTag L Z X l D M i h k v = tag k := by
  rw [bad,payload,tagAt _ (.there .here) _ _ (by rfl),tagMap]
  rfl

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe
end
