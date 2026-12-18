import Q5Bounds.Q5.Lower.Frontend.CodeTermBinary
import Q5Bounds.Q5.Lower.Frontend.CodeVerifierEnd

/-! # The arithmetic term requirement reduces to two local numeral graph laws -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GroundMatrix.Terms
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open CodeInduction CodeInduction.ForcedFinish
open Source.Forcing.Realize.Critical
open RawAccessibleNames (guard)
open RawEventualHeredity (nameEquality)
open RawMemberRepresentative (quotientMember)
open Item1SchemaChallenge (sig)
open Item1IntrinsicQuantified (N)
open Root (Num zero succ plus times)
open MatrixEval (Arg)
open SetArithmetic (Slots two three)
open GraphKit (depth depth_ex depth_and depth_rename)
open VonNeumannArithmetic (ex andF)
open Translation
open Line.Ground (old)
open Link.Accept.Rep (erank qrank)
open Q5Bounds.Frontend.Proof hiding budget
open private LaverWA0.SetArithmetic.Slots.up from Q5Bounds.Theory.Arithmetic
open private Line.Ground.readAll from Q5Bounds.Q5.Lower.Frontend.CodeForceImpIntro
open private Line.Gen.wk Line.Gen.wkTerm Line.Gen.wkGuard from Q5Bounds.Q5.Lower.Frontend.CodeLineGen
variable {F : Ctx} {Γ : Assumptions F} {d e n : Nat} {B : SortContext sig}
variable {s : Slots B [] n} {w : Fin n → Raw F} {σ : Sub B F}
variable {a b : Arg B} {x y u v : Raw F}

theorem atAdd (law : Binary .add) (l : At a) (r : At b) : At (MatrixEval.Limited.plus a b) := by
  intro F Γ d n s w σ m z room g
  rw [valueAdd]
  unfold graphAt at room ⊢
  rw [MatrixEval.Limited.plus,SetArithmetic.graph] at room ⊢
  exact binaryCompare law l r m z room g

theorem atMul (law : Binary .mul) (l : At a) (r : At b) : At (MatrixEval.Limited.times a b) := by
  intro F Γ d n s w σ m z room g
  rw [valueMul]
  unfold graphAt at room ⊢
  rw [MatrixEval.Limited.times,SetArithmetic.graph] at room ⊢
  exact binaryCompare law l r m z room g

theorem allTerms (add : Binary .add) (mul : Binary .mul) : (t : Arg B) → At t
  | .bvar i => var i
  | .fvar i => nomatch i
  | .app Item1SchemaChallenge.Func.zero .nil => atZero
  | .app Item1SchemaChallenge.Func.succ (.cons a .nil) => atSucc (allTerms add mul a)
  | .app Item1SchemaChallenge.Func.add (.cons a (.cons b .nil)) =>
    atAdd add (allTerms add mul a) (allTerms add mul b)
  | .app Item1SchemaChallenge.Func.mul (.cons a (.cons b .nil)) =>
    atMul mul (allTerms add mul a) (allTerms add mul b)
termination_by t => t.size
decreasing_by all_goals simp only [FirstOrder.Term.size, Arguments.size]; omega

theorem convert (add : Binary .add) (mul : Binary .mul) : TermConversion := by
  intro B t
  exact At.term (allTerms add mul t)

theorem calibration (add : Binary .add) (mul : Binary .mul) : Calibration :=
  TermConversion.calibration (convert add mul)

end Q5Bounds.Frontend.SetProof.GroundMatrix.Terms
end
