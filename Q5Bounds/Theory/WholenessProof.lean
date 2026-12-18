import Q5Bounds.Theory.SetTheory
import Q5Bounds.Foundation.Logic.Syntax

/-! The single-sorted membership language and the two ZF axiom schemes.
The signature also contains a unary function, unused in the axioms.
Adapted from `laver_wa0/WholenessProof.lean`. -/
namespace LaverWA0.WholenessProof

open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder

abbrev lang : Signature where
  SortSymbol := Unit
  FuncSymbol := Unit
  RelSymbol := Unit
  funcDomain _ := [()]
  funcCodomain _ := ()
  relDomain _ := [(),()]

private abbrev Expr (B : SortContext lang) := FirstOrder.Term lang B [] ()
private abbrev Form (B : SortContext lang) := Formula lang B []
private def top {B} : Expr (()::B) := .bvar .here
private def wk {B} (t : Expr B) : Expr (()::B) := t.weakenBound ()
private def mem {B} (x y : Expr B) : Form B := .rel () (.cons x (.cons y .nil))

private def onTuple {n B} (φ : HF.Formula n) (s : Fin n → Expr B) : Form B :=
  match φ with
  | .bot => .falsum
  | .eq i j => .equal (s i) (s j)
  | .mem i j => mem (s i) (s j)
  | .imp p q => .imp (onTuple p s) (onTuple q s)
  | .all p => .forallE () (onTuple p (Fin.cases top (wk ∘ s)))

def pureSentence (φ : HF.Formula 0) : Sentence lang := onTuple φ Fin.elim0

private def ctx : Nat → SortContext lang | 0 => [] | n+1 => ()::ctx n
private def slot : (n : Nat) → Fin n → Variable (ctx n) ()
  | 0 => Fin.elim0
  | n+1 => Fin.cases .here (fun k => .there (slot n k))
private abbrev params (n : Nat) (k : Fin n) : Expr (ctx n) := .bvar (slot n k)
private def close : (n : Nat) → Form (ctx n) → Sentence lang
  | 0, p => p
  | n+1, p => close n (.forallE () p)

/-- Full pure Separation and Collection; the candidate x, and then the
witness y in Collection, occupy the newest formula slots. -/
def separation {n} (φ : HF.Formula (n+1)) : Sentence lang :=
  let a := wk (wk top)
  let b := wk top
  let ρ := wk ∘ wk ∘ wk ∘ params n
  close n (.forallE () (.existsE () (.forallE () (.iff (mem top b)
    (.conj (mem top a) (onTuple φ (Fin.cases top ρ)))))))

def collection {n} (φ : HF.Formula (n+2)) : Sentence lang :=
  let total := Formula.forallE () (.imp (mem top (wk top))
    (.existsE () (onTuple φ (Fin.cases top (Fin.cases (wk top) (wk ∘ wk ∘ wk ∘ params n))))))
  let collected := Formula.existsE () (.forallE () (.imp (mem top (wk (wk top)))
    (.existsE () (.conj (mem top (wk (wk top))) (onTuple φ (Fin.cases top
      (Fin.cases (wk top) (wk ∘ wk ∘ wk ∘ wk ∘ params n))))))))
  close n (.forallE () (.imp total collected))

end LaverWA0.WholenessProof
