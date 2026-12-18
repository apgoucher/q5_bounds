import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericEmitEval
import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericGrammarGuard

/-! # The grammar has four instruction shapes

The closure premise concerns only the number registers, the arithmetic
operations in the constructors, and the entries of S. The finite sheet
and its radius are chosen later.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Index.Grammar
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open Item1SchemaChallenge (sig)
open CodeInduction Row.Rejection
open Strong (Pf K pad carry ap extra get)
open SetArithmetic (rename)
open GraphKit (depth depth_rename)
open Probe.Logic.Special
open Row.MP.Witness.Reach (Base)
open Trail (Stage Fits)
open Probe.Calc (Tree avoids)
open Row.Rejection.Flag (Register)
open MatrixEval (E P)
open DecoderArithmetic.Values (num)
open Root.Proof (entryF entryMap entrySize entered)
open private Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e k : Nat} {Γ : List (HF.Formula n)}
    {C : SortContext sig} {t : Stage C m} {f : Fin m → Fin n}
    {W R l M v c L a b x : Fin n} {α β γ : E} {p q : P}
variable {o : Nat} {Δ : List (HF.Formula o)} {g : Fin n → Fin o}
    {η : Nat → Fin n}

inductive TreeRule
  | hit (k : Nat) (α β γ : E)
  | seen (k : Nat) (α β γ : E) (p : TreeRule)
  | lt (α β : E) (p : TreeRule)
  | both (p q : TreeRule)

namespace TreeRule

def Valid (Γ : List (HF.Formula n)) (W : Fin n) (η : Nat → Fin n) : TreeRule → Prop
  | .hit k α β γ => ∀ x a b, Eval Γ η α x → Eval Γ η β a → Eval Γ η γ b →
      Pf Γ (entryF k W x a b) (2^239)
  | .seen k α β γ p => ∀ x a b, Eval Γ η α x → Eval Γ η β a → Eval Γ η γ b →
      Pf Γ (entryF k W x a b) 0 → Valid Γ W η p
  | .lt α β p => ∀ x a, Eval Γ η α x → Eval Γ η β a →
      Pf Γ (.mem x a) 0 → Valid Γ W η p
  | .both p q => Valid Γ W η p ∧ Valid Γ W η q

def render : TreeRule → P
  | .hit k α β γ =>
    .imp (.lt (MatrixEval.Table.plus (MatrixEval.Table.plus α β) γ) (.var 14))
      (MatrixEval.Table.row k α β γ)
  | .seen k α β γ p => .imp (MatrixEval.Table.row k α β γ) p.render
  | .lt α β p => .imp (.lt α β) p.render
  | .both p q => .both p.render q.render

def check : TreeRule → Bool
  | .hit k α β γ => decide (k ≤ 1 ∧ Cheap 18 α ∧ Cheap 18 β ∧ Cheap 18 γ)
  | .seen k α β γ p => decide (k ≤ 1 ∧ Cheap 18 α ∧ Cheap 18 β ∧ Cheap 18 γ) && p.check
  | .lt α β p => decide (Cheap 18 α ∧ Cheap 18 β) && p.check
  | .both p q => p.check && q.check

def cost : TreeRule → Nat
  | .hit .. => 1
  | .seen _ _ _ _ p | .lt _ _ p => p.cost + 1
  | .both p q => max p.cost q.cost + 1

def stable (p : TreeRule) (Γ : List (HF.Formula n)) (W : Fin n) (η : Nat → Fin n) :=
  ∀ {o} {Δ : List (HF.Formula o)} {g : Fin n → Fin o},
    Force.extend g Γ Δ → p.Valid Δ (g W) (g ∘ η)
end TreeRule

open MatrixEval (bvar zero succ binary equal ltCode exCode allCode)

def body : TreeRule :=
  let n := E.var 15
  let d := E.var 16
  let x := E.var 17
  let y := E.var 18
  let z := E.lit 0
  let j := fun (a b : E) => MatrixEval.Coding.pair a b
  let T := TreeRule.seen 0 n
  let A := TreeRule.seen 1 n z
  let f := TreeRule.hit 1 n z
  let u := TreeRule.hit 0 n d
  .both (.lt x n (u (bvar (MatrixEval.Table.plus x d)))) <|
  .both (u (zero E)) <|
  .both (T d x (u (succ x))) <|
  .both (T d x (T d y (.both (u (binary 2 x y)) (u (binary 3 x y))))) <|
  .both (f (j z z)) <| .both (f (j (.lit 1) z)) <|
  .both (T z x (T z y (f (equal x y)))) <|
  .both (T (.lit 1) x (T (.lit 1) y (f (ltCode x y)))) <|
  .both (A x (f (j (.lit 4) x))) <|
  .both (.lt (.lit 4) d (.lt d (.lit 9) (A x (A y (f (j d (j x y))))))) <|
  T (.lit 2) x (.seen 1 (MatrixEval.Table.plus n (.lit 1)) z y
    (.both (f (exCode x y)) (f (allCode x y))))

def Closed (Γ : List (HF.Formula n)) (S : Fin n) :=
  ∀ {o} {Δ : List (HF.Formula o)} {g : Fin n → Fin o}, Force.extend g Γ Δ →
    ∀ η : Nat → Fin o, (∀ j, 15 ≤ j → j ≤ 18 → AddSeed.Pf Δ (number (η j)) 0) →
      body.Valid Δ (g S) η

theorem bodyOk : body.check ∧ body.cost ≤ 18 := by decide +kernel

theorem renderBody : MatrixEval.RejectRoot.Numeric.rules =
    P.all 15 (.all 16 (.all 17 (.all 18 body.render))) := rfl

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Index.Grammar
end
