import Q5Bounds.Q5.Lower.Frontend.CodeRowLimitedGraphPair
import Q5Bounds.Q5.Lower.Frontend.CodeRowReportGuard

/-! # Register reads and comparison of two graph outputs -/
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
open MatrixEval (Arg E shift)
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

private theorem testBvar (i j : Variable B N) :
    test s f (.equal (.bvar i) (.bvar j)) = same (f (s.bound i)) (f (s.bound j)) := by
  rw [test,SetArithmetic.formula,varGraph,varGraph]
  rfl

private theorem sameRead (E : AddSeed.Env Γ) (eq : Pf Γ (.eq x y) 48) :
    Fits Γ (same x y) 84 := by
  have u : Strong.Pf Γ (.eq x x) 2 := (E.refl x).enlarge (by decide) le_rfl
  have v : Strong.Pf Γ (.eq x y) 48 := eq.enlarge (by decide) le_rfl
  exact Trail.Fits.some x (d:=72) ((Trail.done u).and (Trail.done v))

theorem Value.register (A : Base Γ) (j : Nat) (i : Variable B N)
    (h : ρ j = .bvar i) (e : f (s.bound i) = x) (nx : Pf Γ (number x) 512) :
    Value Γ s f ρ (.var j) x 67000 := by
  subst x
  have t : ceiling s f (bound ρ (.var j)) = suc (f (s.bound i)).succ 0 := by
    rw [ceiling,bound,h,valueAt,sucGraph]
    rfl
  refine ⟨nx,?_,?_,?_⟩
  · rw [t]; exact of_decide_eq_true rfl
  · rw [t,ltGraph,sucMap]
    exact guardProof false A.facts nx (by intro u; cases u)
  · rw [test,MatrixEval.Limited.graph,wks,h]
    change Fits Γ (test s.bind (Fin.cases (f (s.bound i)) f)
      (.equal (.bvar (.there i)) (.bvar .here))) _
    rw [testBvar]
    have E := A.facts.data.basis.env
    exact (sameRead E (pad (E.refl (f (s.bound i))) (by decide))).pad (by decide)

theorem Value.equal (l : Value Γ s f ρ a x d)
    (r : Value Γ s.bind (Fin.cases x f) (wks ρ) b y e)
    (E : AddSeed.Env Γ) (eq : Pf Γ (.eq x y) 48) :
    Fits Γ (test s f (MatrixEval.Limited.compareAt ρ a b false))
      (max 512 (max d e)+168) := by
  have t : Fits Γ (test s.bind.bind (Fin.cases y (Fin.cases x f))
      (.equal prev top)) 84 := by
    rw [MatrixEval.Limited.prev,MatrixEval.Limited.top,testBvar]
    exact sameRead E eq
  exact (l.into (r.into t)).pad (by omega)

theorem Value.eqVar (A : Base Γ) (j : Nat) (i : Variable B N)
    (h : ρ j = .bvar i) (e : f (s.bound i) = x) (nx : Pf Γ (number x) 512)
    (r : Value Γ s.bind (Fin.cases x f) (wks ρ) b x d) :
    Fits Γ (test s f (MatrixEval.Limited.compareAt ρ (.var j) b false))
      (max 67000 d+168) := by
  have E := A.facts.data.basis.env
  exact ((Value.register A j i h e nx).equal r E (pad (E.refl x) (by decide))).pad (by omega)

theorem Value.less (l : Value Γ s f ρ a x d)
    (r : Value Γ s.bind (Fin.cases x f) (wks ρ) b y e)
    (A : Base Γ) (lt : Pf Γ (.mem x y) 48) :
    Fits Γ (test s f (MatrixEval.Limited.compareAt ρ a b true))
      (max (2^220) (max d e)+168) := by
  have t : Fits Γ (test s.bind.bind (Fin.cases y (Fin.cases x f))
      (RawEndpoint.lt prev top)) (2^220) := by
    rw [test,MatrixEval.Limited.prev,MatrixEval.Limited.top,Probe.less,ltAtMap]
    exact Trail.done ((ltFrom A.facts l.num r.num lt).enlarge (by decide) le_rfl)
  exact (l.into (r.into t)).pad (by omega)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Calc
end
