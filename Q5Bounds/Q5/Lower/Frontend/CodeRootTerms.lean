import Q5Bounds.Q5.Lower.Frontend.Costed

/-! Arithmetic of the verifier, in open numerical terms. In particular
the two arms of `pair` coincide with the two clauses of
`MatrixEval.Limited.operation` and use the same witness bound. -/
namespace Q5Bounds.Frontend.CodeInduction.Root
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive

abbrev Num (F : Ctx) := Expr F .num
variable {F : Ctx}

def zero : Num F := .app (σ := language) .zero .nil
def succ (x : Num F) : Num F := .app (σ := language) .succ (.cons x .nil)
def plus (x y : Num F) : Num F := .app (σ := language) .add (.cons x (.cons y .nil))
def times (x y : Num F) : Num F := .app (σ := language) .mul (.cons x (.cons y .nil))

def lt (x y : Num F) : Form F :=
  .existsE .num (.equal (.app (σ := language) .add (.cons (x.weakenBound Kind.num)
    (.cons (.app (σ := language) .succ (.cons (.bvar .here) .nil)) .nil)))
    (y.weakenBound Kind.num))

def pair (x y z : Num F) : Form F := .conj
  ((lt x y).imp (.equal (plus (times y y) x) z))
  ((lt x y).neg.imp (.equal (plus (plus (times x x) x) y) z))

def cap (x y : Num F) : Num F :=
  succ (plus (plus (times x x) (times y y)) (plus (times x y) (plus x y)))

def limit (a b c d e : Num F) : Num F := succ (plus (plus a b) (plus c (plus d e)))

end Q5Bounds.Frontend.CodeInduction.Root
