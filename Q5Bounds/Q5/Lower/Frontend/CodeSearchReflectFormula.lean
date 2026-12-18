import Q5Bounds.Q5.Lower.Frontend.CodeSearchReflectDown

/-! # The canonical arithmetic translation on check names -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open GraphKit (depth depth_rename depth_and depth_ex)
open Force
open SetArithmetic (rename two three)
open private Line.rename_and Line.rename_ex Line.rename_comp Line.rename_number
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private Line.Ground.depth_bound from Q5Bounds.Q5.Lower.Frontend.CodeLineGround
variable {n m r d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {w : Site n} {f : Fin n → Fin m} {σ τ : Fin r → Fin n}
    {x y p q t z : Fin n} {a b : HF.Formula r} {u : HF.Formula (r+1)}
    {P Q : HF.Formula n}
attribute [local irreducible] Force.tr

open YesMetaZFC.Logic FirstOrder
open Item1SchemaChallenge (sig)
open MatrixEval (Arg)
open SetArithmetic (Slots)
open Q5Bounds.Theory
open private LaverWA0.SetArithmetic.noSlots from Q5Bounds.Theory.Arithmetic

def Equations (Γ : List (HF.Formula n)) (w : Site n) : Prop :=
  ∀ {B : SortContext sig} {r : Nat} (s : Slots B [] r) (a b : Arg B),
    Agrees Γ w (SetArithmetic.formula ArithmeticPath.canonical s (.equal a b))

theorem Equations.map (h : Equations Γ w) (i : Force.extend f Γ Δ) :
    Equations Δ (w.map f) := by
  intro B r s a b
  exact (h s a b).map i

theorem Agrees.neg (s : SiteRules Γ w) (h : Agrees Γ w a) : Agrees Γ w (N a) :=
  Agrees.imp s h bot

theorem Agrees.and (s : SiteRules Γ w) (h : Agrees Γ w a) (k : Agrees Γ w b) :
    Agrees Γ w (andF a b) :=
  Agrees.neg s (Agrees.imp s h (Agrees.neg s k))

theorem Agrees.some (s : SiteRules Γ w) (h : Agrees Γ w u) :
    Agrees Γ w (someNat u) :=
  Agrees.neg s (Agrees.double s (Agrees.every s (Agrees.neg s h)))

theorem formula (h : SiteRules Γ w) (q : Equations Γ w)
    {r : Nat} {B F : SortContext sig} (f : F = []) (s : Slots B F r) :
    (a : Formula sig B F) →
      Agrees Γ w (SetArithmetic.formula ArithmeticPath.canonical s a)
  | .falsum => by rw [SetArithmetic.formula]; exact bot
  | .truth => by rw [SetArithmetic.formula]; exact Agrees.imp h bot bot
  | .rel _ _ => by rw [SetArithmetic.formula]; exact bot
  | .equal (sort:=.set) _ _ => by rw [SetArithmetic.formula]; exact bot
  | .equal (sort:=.num) a b => by subst F; exact q s a b
  | .neg a => by rw [SetArithmetic.formula]; exact Agrees.neg h (formula h q f s a)
  | .imp a b => by
    rw [SetArithmetic.formula]
    exact Agrees.imp h (formula h q f s a) (formula h q f s b)
  | .disj a b => by
    rw [SetArithmetic.formula]
    exact Agrees.imp h (Agrees.neg h (formula h q f s a)) (formula h q f s b)
  | .conj a b => by
    rw [SetArithmetic.formula]
    exact Agrees.and h (formula h q f s a) (formula h q f s b)
  | .iff a b => by
    rw [SetArithmetic.formula]
    exact Agrees.and h (Agrees.imp h (formula h q f s a) (formula h q f s b))
      (Agrees.imp h (formula h q f s b) (formula h q f s a))
  | .forallE .num a => by
    rw [SetArithmetic.formula]
    exact Agrees.every h (formula h q f s.bind a)
  | .existsE .num a => by
    rw [SetArithmetic.formula]
    exact Agrees.some h (formula h q f s.bind a)
  | .forallE .set _ => by rw [SetArithmetic.formula]; exact bot
  | .existsE .set _ => by rw [SetArithmetic.formula]; exact bot
termination_by structural a => a

theorem numerical (h : SiteRules Γ w) (q : Equations Γ w)
    (P : MatrixEval.P) : Agrees Γ w (matrix P) :=
  formula h q rfl LaverWA0.SetArithmetic.noSlots.bind.bind.bind
    (MatrixEval.Limited.compile MatrixEval.Limited.top MatrixEval.registers P)

end Q5Bounds.Frontend.SetProof.Search.Reflection
end
