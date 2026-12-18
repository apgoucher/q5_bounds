import Q5Bounds.Q5.Lower.Frontend.CodeSearchReflectExist

/-! # Structural comparison of arbitrary numerical equations

A graph is compared only on numerical inputs and outputs. The three
occurrences of an unrestricted binder require extra evidence of the
bound slot's numerical type. In particular, the outer binder of a
binary operation is handled without assuming the inner slot is numeric.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open Item1SchemaChallenge (sig)
open MatrixEval (Arg)
open CodeInduction
open GraphKit (depth depth_rename)
open SetArithmetic (Slots rename two three)
open Q5Bounds.Theory
open private LaverWA0.SetArithmetic.Slots.up from Q5Bounds.Theory.Arithmetic
open private Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private Force.trRename from Q5Bounds.Q5.Lower.Frontend.CodeSetForceProof
variable {n m r : Nat} {Γ : List (HF.Formula n)} {w : Force.Site n}
    {B : SortContext sig} {a : HF.Formula r}

theorem Agrees.reindex (h : Agrees Γ w a) (ι : Fin r → Fin m) :
    Agrees Γ w (rename ι a) := by
  intro z j Δ f e p σ τ v x
  rw [depth_rename] at z
  have y : Args Δ (w.map f) (σ ∘ ι) (τ ∘ ι) :=
    ⟨fun i => x.num (ι i), fun i => x.live (ι i), fun i => x.check (ι i)⟩
  obtain ⟨l,r⟩ := h z e v y
  constructor <;> rw [Line.rename_comp,Force.trRename,cost,depth_rename]
  · exact l
  · exact r

/-- Five comparisons on check names. No bound on the number of
    bound variables in the surrounding formula enters this list. -/
structure SymbolTests (Γ : List (HF.Formula n)) (w : Force.Site n) : Prop where
  same : Agrees Γ w (HF.Formula.eq (0 : Fin 2) 1)
  zero : Agrees Γ w ArithmeticPath.canonical.zero
  succ : Agrees Γ w ArithmeticPath.canonical.succ
  add : Agrees Γ w ArithmeticPath.canonical.add
  mul : Agrees Γ w ArithmeticPath.canonical.mul

abbrev valueAt (s : Slots B [] r) (i : Fin r) (a : Arg B) :=
  SetArithmetic.graph ArithmeticPath.canonical s i a

structure Outputs (Γ : List (HF.Formula n)) (w : Force.Site n) : Prop where
  left {B : SortContext sig} {r : Nat} (s : Slots B [] r) (a : Arg B)
      (Q : HF.Formula (r+1)) :
    Out Γ w (andF (valueAt s.up 0 a) Q)
  right {B : SortContext sig} {r : Nat} (s : Slots B [] r) (a : Arg B)
      (P Q : HF.Formula (r+1)) :
    Out Γ w (andF P (andF (valueAt s.up 0 a) Q))
  outer {B : SortContext sig} {r : Nat} (s : Slots B [] r) (a : Arg B)
      (Q : HF.Formula (r+2)) :
    Out Γ w (ex (andF (valueAt s.up.up 1 a) Q))

variable (site : SiteRules Γ w) (ord : Force.Preorder Γ w)
    (types : Outputs Γ w) (tests : SymbolTests Γ w)

theorem SymbolTests.binary (s : Slots B [] r) (z : Fin r) (a b : Arg B)
    {F : HF.Formula 3} (op : Agrees Γ w F)
    (l : Agrees Γ w (valueAt s.up.up 1 a)) (r : Agrees Γ w (valueAt s.up.up 0 b))
    (site : SiteRules Γ w) (ord : Force.Preorder Γ w) (types : Outputs Γ w) :
    Agrees Γ w (ex (ex (andF (valueAt s.up.up 1 a)
      (andF (valueAt s.up.up 0 b) (rename (three 1 0 z.succ.succ) F))))) :=
  Agrees.unrestricted site ord (types.outer s a _)
    (Agrees.unrestricted site ord (types.right s.up b _ _)
      (Agrees.and site l (Agrees.and site r (op.reindex _))))

include site ord types tests in
theorem compareTerm {r : Nat} (s : Slots B [] r) (z : Fin r) :
    (t : Arg B) → Agrees Γ w (valueAt s z t)
  | .bvar i => by
    rw [valueAt, SetArithmetic.graph]
    exact tests.same.reindex (two z (s.bound i))
  | .fvar i => nomatch i
  | .app Item1SchemaChallenge.Func.zero .nil => by
    rw [valueAt, SetArithmetic.graph]
    exact tests.zero.reindex _
  | .app Item1SchemaChallenge.Func.succ (.cons a .nil) => by
    rw [valueAt, SetArithmetic.graph]
    exact Agrees.unrestricted site ord (types.left s a _)
      (Agrees.and site (compareTerm s.up 0 a) (tests.succ.reindex (two 0 z.succ)))
  | .app Item1SchemaChallenge.Func.add (.cons a (.cons b .nil)) => by
    rw [valueAt, SetArithmetic.graph]
    exact SymbolTests.binary s z a b tests.add (compareTerm s.up.up 1 a)
      (compareTerm s.up.up 0 b) site ord types
  | .app Item1SchemaChallenge.Func.mul (.cons a (.cons b .nil)) => by
    rw [valueAt, SetArithmetic.graph]
    exact SymbolTests.binary s z a b tests.mul (compareTerm s.up.up 1 a)
      (compareTerm s.up.up 0 b) site ord types
termination_by t => t.size
decreasing_by all_goals simp only [FirstOrder.Term.size, Arguments.size]; omega

include site ord types tests in
theorem equationsOfSymbols : Equations Γ w := by
  intro B r s a b
  rw [SetArithmetic.formula]
  exact Agrees.unrestricted site ord (types.left s a _)
    (Agrees.and site (compareTerm site ord types tests s.up 0 a)
      (compareTerm site ord types tests s.up 0 b))

end Q5Bounds.Frontend.SetProof.Search.Reflection
end
