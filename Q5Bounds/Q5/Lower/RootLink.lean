import Q5Bounds.Q5.Lower.Frontend.TestRank
import Q5Bounds.Q5.Lower.RejectRoot
import Q5Bounds.Q5.Lower.RootClose
import Q5Bounds.Q5.Lower.Superhuge
import Q5Bounds.Q5.Lower.Two.Theory

/-! # Compare a translated body with the actual conclusion of the proof

Open the numerical header once. Both the graph of the translation
and the proof checker see the very same matrix code. A discrepancy
can be witnessed at a finite search bound depending on the input.
-/
namespace Q5Bounds.Q5.Lower.MatrixEval.RejectRoot.Numeric
open LaverWA0 YesMetaZFC.Logic FirstOrder
open SetArithmetic (Symbols)
open Item1IntrinsicQuantified (N)
open CodePair (join join_eq)
open Coding (pair)
open RejectPath (Pattern)
open private Q5Bounds.Q5.Lower.MatrixEval.RejectRoot.ex
  Q5Bounds.Q5.Lower.MatrixEval.RejectRoot.conj
  Q5Bounds.Q5.Lower.MatrixEval.RejectRoot.domain
  Q5Bounds.Q5.Lower.MatrixEval.RejectRoot.first
  Q5Bounds.Q5.Lower.MatrixEval.RejectRoot.neg
  Q5Bounds.Q5.Lower.MatrixEval.RejectRoot.imp
  Q5Bounds.Q5.Lower.MatrixEval.RejectRoot.all
  from Q5Bounds.Q5.Lower.RejectRoot
open private Q5Bounds.Q5.Lower.MatrixEval.RejectPath.Pattern.eval_read
  from Q5Bounds.Q5.Lower.RejectPatterns

open Q5Bounds.Q5.Lower.MatrixEval.RejectRoot (ex conj imp domain first neg all)
open Q5Bounds.Q5.Lower.MatrixEval.RejectPath.Pattern (eval_read)
variable {S : Symbols} {L z x a b t : Nat}

private theorem pairN (x y : Nat) : pair x y = join x y := rfl

theorem outer_injective (S : Symbols) : Function.Injective (outerCode S) := by
  intro a b e
  simp only [outerCode,ex,conj,neg,imp,all,Pattern.read,pairN,join_eq] at e
  exact e.2.1.2.2.1.2.1.2.2.2.1

def link (S : Symbols) (test : P) : P :=
  let body := (ex (conj (domain S first) .x)).read (E.var 10) (.lit 0) (.lit 0) (.lit 0)
  .ex 9 <| .ex 10 <| .ex 11 <| .both
    (.eq (.var 1) (pair (E.var 9) (pair (pair (E.lit 0) body) (.var 11)))) test

theorem link_depth (S : Symbols) (test : P) :
    Q5Bounds.Frontend.Uniform.testDepth (link S test) =
      max 2 (Q5Bounds.Frontend.Uniform.testDepth test) := rfl

def Detects (S : Symbols) (test : P) : Prop :=
  ∀ {L} (ρ : Nat → Nat), test.limited L ρ ↔ Missing S L (ρ 9) (ρ 10)

variable {test : P}

theorem fields_link (correct : Detects S test) (ρ : Nat → Nat) :
    (link S test).limited L ρ ↔
    ∃ x, x < L ∧ ∃ a, a < L ∧ ∃ t, t < L ∧
      ρ 1 = join x (join (join 0 (outerCode S a)) t) ∧ Missing S L x a := by
  unfold Detects at correct
  simp only [link,P.limited,Table.pair_eval,eval_read,correct]
  rfl

theorem safe_link (correct : Detects ArithmeticPath.canonical test) :
    Rejector ZFCsuperTwo (link ArithmeticPath.canonical test) := by
  intro p hp D n L hit
  obtain ⟨x,_,a,_,t,_,eq,miss⟩ := (fields_link correct _).mp hit
  change ProofCode.input D = _ at eq
  obtain ⟨rfl,h⟩ := join_eq.mp eq
  have tree : ∃ r, ProofCode.tree D =
      join (join 0 (outerCode ArithmeticPath.canonical (part ArithmeticPath.canonical p))) r := by
    rw [← translated_header,ProofCode.tree.eq_def]
    exact ⟨_,rfl⟩
  obtain ⟨r,e⟩ := tree
  rw [e] at h
  obtain rfl := outer_injective _ (join_eq.mp (join_eq.mp h).1).2
  exact accepted (Code.translated _ _ hp.arithmetic) miss

end Q5Bounds.Q5.Lower.MatrixEval.RejectRoot.Numeric
