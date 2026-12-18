import Q5Bounds.Embeddings.Relations
import Q5Bounds.Theory.Ordinals

/-! A finite formula describing the action of the graph on relations. -/

namespace Q5Bounds.DoughertyJech.Embeddings

open LaverWA0 VonNeumannArithmetic
open SetArithmetic (three rename)
open Q5Bounds.Theory (transitiveFormula)

namespace Relations

variable {n : Nat}

def subF (U A : Fin n) : HF.Formula n := .all (.imp (.mem 0 A.succ) (.mem 0 U.succ))

private def iffF (p q : HF.Formula n) := andF (.imp p q) (.imp q p)

def resultF (op : Basic) (U A B R : Fin n) : HF.Formula n :=
  .all (iffF (.mem 0 R.succ) (andF (.mem 0 U.succ)
    (rename (Fin.cases 0 (three U.succ A.succ B.succ)) (formula op))))

private def domainF : HF.Formula 3 :=
  .all (.imp (subF 1 0) <| ex <|
    andF (entry 4 1 0) <| andF (subF 3 0) <| andF (.imp (.mem 1 2) (.mem 0 3))
      (.all (.imp (entry 5 2 0) (.eq 1 0))))

private def membershipF : HF.Formula 3 :=
  .all <| .all <| .all <| .all <| .imp (.mem 3 4) <| .imp (subF 4 1) <|
    .imp (entry 6 3 2) <| .imp (entry 6 1 0) (iffF (.mem 3 1) (.mem 2 0))

private def lawF (op : Basic) : HF.Formula 3 :=
  .all <| .all <| .all <| .all <| .all <| .all <|
    .imp (subF 6 5) <| .imp (subF 6 4) <| .imp (resultF op 6 5 4 3) <|
    .imp (entry 8 5 2) <| .imp (entry 8 4 1) <| .imp (entry 8 3 0) (resultF op 7 2 1 0)

private def allOps (p : Basic → HF.Formula n) : HF.Formula n :=
  andF (p .bot) <| andF (p .imp) <| andF (p .eq) <| andF (p .mem) <|
    andF (p .all) <| andF (p .first) <| andF (p .lift) (p .const)

/-- In slots 0, 1 and 2 are U, W and the graph g. -/
def certificateFormula : HF.Formula 3 :=
  andF (transitiveFormula 0) (andF domainF (andF membershipF (allOps lawF)))

end Relations
end Q5Bounds.DoughertyJech.Embeddings
