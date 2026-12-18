import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericEmitEval
import Q5Bounds.Q5.Lower.Frontend.CodeSiteComparisonEmission
import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericGrammarGuard

/-! # Positive closure obligations for the translation table

A demand assumes a positive row, while an output supplies one. Only the
scanner surrounds outputs by a size guard. The positive rules use the
witnesses for the arithmetic expressions, without referring to scanner
stages, table limits or residue selectors. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Index
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open YesMetaZFC.Logic FirstOrder
open Item1SchemaChallenge (sig)
open SetArithmetic (rename)
open Row.MP.Witness.Reach (Base)
open Row.Rejection
open Row.Rejection.Probe.Calc (Tree avoids)
open Trail (Fits Stage Small)
open Row.Rejection.Flag (Register)
open Strong (Pf K pad get ap extra carry)
open GraphKit (depth depth_rename)
open MatrixEval (P E)
open MatrixEval.Coding (pair)
open MatrixEval.Table (row)
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open DecoderArithmetic.Values (num)
open private Line.rename_plus Line.rename_num Line.rename_pair Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {B : SortContext sig} {n m o j k d : Nat} {Γ : List (HF.Formula n)}
  {Δ : List (HF.Formula o)} {g : Fin n → Fin o} {t : Stage B m} {f : Fin m → Fin n}
  {η : Nat → Fin n} {x y z a b c R L M l v H : Fin n} {α β γ : E} {p q : P}
open Probe.Logic.Special
open Root.Proof (entryF)
variable {mode : Bool} {s : Fin n}

namespace Emit
inductive Rule
  | both (l r : Rule)
  | demand (j : Nat) (h a b : E) (rest : Rule)
  | output (a b : E)

def width (term : Bool) := if term then 20 else 19
def key (term : Bool) : E := if term then pair (E.var 15) (.var 20) else .lit 0
def prefixAt (term : Bool) : E := if term then .var 15 else .lit 0
def tag (term : Bool) := if term then 0 else 1

def test (m : Bool) : Rule → P
  | .both l r => .both (test m l) (test m r)
  | .demand j h a b rest => .imp (MatrixEval.Table.row j h a b) (test m rest)
  | .output a b => .imp (.lt (MatrixEval.Table.plus (MatrixEval.Table.plus (prefixAt m) a) b)
      (.var 14)) (MatrixEval.Table.row (tag m) (key m) a b)

def cost : Rule → Nat
  | .both l r => max (cost l) (cost r) + 24
  | .demand _ _ _ _ rest => max (cost rest) (2^239+24000) + 6 + 3*2^225
  | .output _ _ => 2^239+2^231

def checkedAt (m : Bool) : Rule → Bool
  | .both l r => checkedAt m l && checkedAt m r
  | .demand j h a b rest => decide (j ≤ 1 ∧ Cheap (width m) h ∧ Cheap (width m) a ∧
      Cheap (width m) b) && checkedAt m rest
  | .output a b => decide (Cheap (width m) a ∧ Cheap (width m) b)

def Closed : {n : Nat} → List (HF.Formula n) → Fin n → (Nat → Fin n) → Bool → Rule → Prop
  | _, Γ, H, η, m, .both l r => Closed Γ H η m l ∧ Closed Γ H η m r
  | n, Γ, H, η, m, .demand j h a b rest =>
    ∀ {o} {Δ : List (HF.Formula o)} {g : Fin n → Fin o}, Force.extend g Γ Δ →
      ∀ x y z, Eval Δ (g ∘ η) h x → Eval Δ (g ∘ η) a y → Eval Δ (g ∘ η) b z →
        Pf Δ (entryF j (g H) x y z) 0 → Closed Δ (g H) (g ∘ η) m rest
  | n, Γ, H, η, m, .output a b =>
    ∀ {o} {Δ : List (HF.Formula o)} {g : Fin n → Fin o}, Force.extend g Γ Δ →
      ∀ x y z, Eval Δ (g ∘ η) (key m) x → Eval Δ (g ∘ η) a y → Eval Δ (g ∘ η) b z →
        Pf Δ (entryF (tag m) (g H) x y z) (2^239)

open private MatrixEval.RejectRoot.Numeric.Emit.low
  MatrixEval.RejectRoot.Numeric.Emit.arr
  MatrixEval.RejectRoot.Numeric.Emit.neg
  MatrixEval.RejectRoot.Numeric.Emit.conj
  MatrixEval.RejectRoot.Numeric.Emit.all
  MatrixEval.RejectRoot.Numeric.Emit.ex
  MatrixEval.RejectRoot.Numeric.Emit.eq
  MatrixEval.RejectRoot.Numeric.Emit.bi
  MatrixEval.RejectRoot.Numeric.Emit.double
  MatrixEval.RejectRoot.Numeric.Emit.dom
  MatrixEval.RejectRoot.Numeric.Emit.base
  MatrixEval.RejectRoot.Numeric.Emit.sum
  MatrixEval.RejectRoot.Numeric.Emit.prod
  MatrixEval.RejectRoot.Numeric.Emit.unary
  from Q5Bounds.Q5.Lower.RootMatch
open MatrixEval.RejectRoot.Numeric
open MatrixEval (bvar op quant equal binary)

def terms : Rule :=
  let S := ArithmeticPath.canonical
  let d := E.var 15
  let x := E.var 16
  let y := E.var 17
  let a := E.var 18
  let b := E.var 19
  let z := E.var 20
  let k := E.lit 0
  let i := E.lit 1
  let j := E.lit 2
  .both (.output (bvar x) (MatrixEval.RejectRoot.Numeric.Emit.eq z (MatrixEval.Table.plus x d))) <|
  .both (.output (MatrixEval.zero E) (MatrixEval.RejectRoot.Numeric.Emit.base S z)) <|
  .both (.demand 0 (pair (MatrixEval.Table.plus d i) k) x a
    (.output (MatrixEval.succ x) (MatrixEval.RejectRoot.Numeric.Emit.unary S z a))) <|
  .demand 0 (pair (MatrixEval.Table.plus d j) i) x a <|
  .demand 0 (pair (MatrixEval.Table.plus d j) k) y b <|
  .both (.output (binary 2 x y) (MatrixEval.RejectRoot.Numeric.Emit.double a b (MatrixEval.RejectRoot.Numeric.Emit.sum S z)))
    (.output (binary 3 x y) (MatrixEval.RejectRoot.Numeric.Emit.double a b (MatrixEval.RejectRoot.Numeric.Emit.prod S z)))

def formulas : Rule :=
  let S := ArithmeticPath.canonical
  let x := E.var 16
  let y := E.var 17
  let a := E.var 18
  let b := E.var 19
  let k := E.lit 0
  let i := E.lit 1
  let ex' := MatrixEval.RejectRoot.Numeric.Emit.ex
  let all' := MatrixEval.RejectRoot.Numeric.Emit.all
  .both (.output (pair k k) MatrixEval.RejectRoot.Numeric.Emit.low) <|
  .both (.output (pair i k) (MatrixEval.RejectRoot.Numeric.Emit.arr MatrixEval.RejectRoot.Numeric.Emit.low MatrixEval.RejectRoot.Numeric.Emit.low)) <|
  .both (.demand 0 (pair i k) x a (.demand 0 (pair i k) y b
    (.output (equal x y) (ex' (MatrixEval.RejectRoot.Numeric.Emit.conj a b))))) <|
  .both (.demand 1 k x a (.output (pair (E.lit 4) x) (MatrixEval.RejectRoot.Numeric.Emit.neg a))) <|
  .both (.demand 1 k x a <| .demand 1 k y b <|
    .both (.output (op 5 x y) (MatrixEval.RejectRoot.Numeric.Emit.bi 5 a b)) <|
    .both (.output (op 6 x y) (MatrixEval.RejectRoot.Numeric.Emit.bi 6 a b)) <|
    .both (.output (op 7 x y) (MatrixEval.RejectRoot.Numeric.Emit.bi 7 a b)) (.output (op 8 x y) (MatrixEval.RejectRoot.Numeric.Emit.bi 8 a b))) <|
  .demand 1 k x a <|
  .both (.output (quant 9 x) (all' (MatrixEval.RejectRoot.Numeric.Emit.arr (MatrixEval.RejectRoot.Numeric.Emit.dom S) a)))
    (.output (quant 10 x) (ex' (MatrixEval.RejectRoot.Numeric.Emit.conj (MatrixEval.RejectRoot.Numeric.Emit.dom S) a)))

def conditions := P.lt (.var 20) (.lit 2)
def termCheck := P.all 20 (.imp conditions (test true terms))
theorem shape : compat = P.all 15 (Stage.loop4 (.both termCheck (test false formulas))) := rfl

set_option maxHeartbeats 960000 in
theorem termsChecked : checkedAt true terms = true ∧ cost terms ≤ 2^240 := by decide +kernel
set_option maxHeartbeats 960000 in
theorem formulasChecked : checkedAt false formulas = true ∧ cost formulas ≤ 2^240 := by decide +kernel

end Emit

def EmissionClosed (Γ : List (HF.Formula n)) (H : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {g : Fin n → Fin m}, Force.extend g Γ Δ →
    ∀ (η : Nat → Fin m) (mode : Bool),
      (∀ j, 15 ≤ j → j ≤ Emit.width mode → AddSeed.Pf Δ (number (η j)) 0) →
      (mode = true → ∃ t, AddSeed.Pf Δ (numeralF t 2) 0 ∧ AddSeed.Pf Δ (.mem (η 20) t) 0) →
      Emit.Closed Δ (g H) η mode (if mode then Emit.terms else Emit.formulas)

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Index
end
