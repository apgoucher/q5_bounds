import Q5Bounds.Theory
import Q5Bounds.Theory.Ordinals

/-!
# Shared membership formulas for the period-32 lower bound

All the nonlogical axioms below are pure membership sentences. The ambient
signature is shared with the numerical translation so that the same Hilbert
proof syntax works unchanged. In particular, no axiom mentions the extra
unary function of that signature.

The ultrafilter definition uses only quantification over sets. Graphs
use Kuratowski ordered pairs. The pointed order type and the full
2-superhuge axiom are defined in `Two/Theory.lean`.
-/

namespace Q5Bounds.Q5.Lower
open LaverWA0 WholenessProof
open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder

namespace Superhuge
open VonNeumannArithmetic
open SetArithmetic (Form)
open Q5Bounds.Theory (ordinalFormula)

variable {n : Nat}
def notF (p : Form n) : Form n := .imp p .bot
def both (p q : Form n) : Form n := andF (.imp p q) (.imp q p)

def subset (a b : Fin n) : Form n := .all (.imp (.mem 0 a.succ) (.mem 0 b.succ))

def mapOn (g a b : Fin n) : Form n :=
  andF (functional g) (andF
    (.all (.imp (.mem 0 a.succ) (ex (andF (.mem 0 b.succ.succ) (entry g.succ.succ 1 0)))))
    (.all (.imp (.mem 0 g.succ) (ex (ex (andF (.mem 1 a.succ.succ.succ)
      (andF (.mem 0 b.succ.succ.succ) (ordered 1 0 2))))))))

def bijective (g a b : Fin n) : Form n :=
  andF (mapOn g a b) (andF
    (.all (.imp (.mem 0 b.succ) (ex (andF (.mem 0 a.succ.succ) (entry g.succ.succ 0 1)))))
    (.all (.all (.all (.imp (entry g.succ.succ.succ 2 0)
      (.imp (entry g.succ.succ.succ 1 0) (.eq 2 1)))))))

def uncountableCardinal (κ : Fin n) : Form n :=
  andF (ordinalFormula κ) (andF
    (ex (andF (.mem 0 κ.succ) (.all (both (.mem 0 1) (number 0)))))
    (.all (.imp (.mem 0 κ.succ) (notF (ex (bijective 0 1 κ.succ.succ))))))

def ultrafilter (U D : Fin n) : Form n :=
  let proper := HF.Formula.all (.imp (.mem 0 U.succ)
    (andF (subset 0 D.succ) (ex (.mem 0 1))))
  let upward := HF.Formula.all (.all (.imp (.mem 1 U.succ.succ)
    (.imp (subset 1 0) (.imp (subset 0 D.succ.succ) (.mem 0 U.succ.succ)))))
  let meet := HF.Formula.all (.all (.imp (.mem 1 U.succ.succ) (.imp (.mem 0 U.succ.succ)
    (ex (andF (.mem 0 U.succ.succ.succ) (andF (subset 0 2) (subset 0 1)))))))
  let ultra := HF.Formula.all (.imp (subset 0 D.succ)
    (orF (.mem 0 U.succ) (ex (andF (.mem 0 U.succ.succ)
      (.all (.imp (.mem 0 1) (notF (.mem 0 2))))))))
  andF (.mem D U) (andF proper (andF upward (andF meet ultra)))

def fine (U lam : Fin n) : Form n :=
  .all (.imp (.mem 0 lam.succ) (ex (andF (.mem 0 U.succ.succ)
    (.all (.imp (.mem 0 1) (.mem 2 0))))))

def complete (U κ : Fin n) : Form n :=
  .all (.imp (.mem 0 κ.succ) (.all (.imp (mapOn 0 1 U.succ.succ)
    (ex (andF (.mem 0 U.succ.succ.succ)
      (.all (.all (.imp (entry 3 1 0) (subset 2 0)))))))))

def normal (U lam : Fin n) : Form n :=
  let regressive : Form (n+2) := .all (.all (.imp (entry 2 1 0) (.mem 0 1)))
  let constant : Form (n+2) := ex (ex (andF (.mem 1 lam.succ.succ.succ.succ)
    (andF (.mem 0 U.succ.succ.succ.succ)
      (andF (subset 0 3) (.all (.imp (.mem 0 1) (entry 3 0 2)))))))
  .all (.imp (.mem 0 U.succ) (.all (.imp (mapOn 0 1 lam.succ.succ)
    (.imp regressive constant))))

end Superhuge

/-- ZF with pure Separation and Collection, in the shared signature. -/
inductive PureZF : Theory lang where
  | core (ax : PureZFCore.Axiom) : PureZF (pureSentence (PureZFCore.sentence ax))
  | sep {n} (φ : HF.Formula (n+1)) : PureZF (separation φ)
  | collect {n} (φ : HF.Formula (n+2)) : PureZF (collection φ)

end Q5Bounds.Q5.Lower
