import Q5Bounds.Compiler.Calculus

/-! # Formulas for bisimulation and coding binary relations by classes -/

namespace LaverWA0.RawBisimulation

open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus

abbrev Pattern := Formula language [.raw,.raw] []
abbrev PairTest := Formula language [.raw,.raw,.cls] []
private abbrev RTerm (B : Ctx) := FirstOrder.Term language B [] .raw
private abbrev CTerm (B : Ctx) := FirstOrder.Term language B [] .cls
private abbrev Fml (B : Ctx) := Formula language B []
private abbrev top {B : Ctx} {s : Kind} : FirstOrder.Term language (s::B) [] s := .bvar .here
private abbrev wk {B : Ctx} {s : Kind} (t : Kind) (x : FirstOrder.Term language B [] s) := x.weakenBound t
private def rawMem {B} (x y : RTerm B) : Fml B := .rel .member (.cons x (.cons y .nil))

/-- In a pattern, the newest bound variable is the left operand. -/
def binary {B} (p : Pattern) (x y : RTerm B) : Fml B :=
  p.substitute (.map (VariableSubstitution.cons x (VariableSubstitution.cons y VariableSubstitution.empty))
    VariableSubstitution.empty)

def incidence {B} (p : PairTest) (c : CTerm B) (x y : RTerm B) : Fml B :=
  p.substitute (.map (VariableSubstitution.cons x (VariableSubstitution.cons y
    (VariableSubstitution.cons c VariableSubstitution.empty))) VariableSubstitution.empty)

private def forward {B} (p : PairTest) (c : CTerm B) (x y : RTerm B) : Fml B :=
  .forallE .raw ((rawMem top (wk .raw x)).imp (.existsE .raw ((rawMem top (wk .raw (wk .raw y))).conj
    (incidence p (wk .raw (wk .raw c)) (wk .raw top) top))))
private def backward {B} (p : PairTest) (c : CTerm B) (x y : RTerm B) : Fml B :=
  .forallE .raw ((rawMem top (wk .raw y)).imp (.existsE .raw ((rawMem top (wk .raw (wk .raw x))).conj
    (incidence p (wk .raw (wk .raw c)) top (wk .raw top)))))
private def soundCode {B} (p : PairTest) (c : CTerm B) : Fml B :=
  .forallE .raw (.forallE .raw (
    let g := wk .raw (wk .raw c)
    let a : RTerm _ := wk .raw top
    (incidence p g a top).imp ((forward p g a top).conj (backward p g a top))))

/-- The class quantifier ranges over the ambient Henkin class sort. -/
def equalityPattern (p : PairTest) : Pattern :=
  .existsE .cls ((soundCode p top).conj (incidence p top (wk .cls top) (wk .cls (wk .raw top))))

def membershipPattern (p : PairTest) : Pattern :=
  .existsE .raw ((rawMem top (wk .raw (wk .raw top))).conj
    (binary (equalityPattern p) (wk .raw top) top))

end LaverWA0.RawBisimulation

/-! A raw name can code an ordered pair even when two different names code the
same pair. It suffices that a code determines its two coordinates. Unary class
comprehension then codes every definable binary relation in a Henkin model. -/
namespace LaverWA0.RawRelationCodes

open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus RawBisimulation

abbrev Pairing := Formula language [.raw,.raw,.raw] []
private abbrev Fml (B : Ctx) := Formula language B []
private abbrev RT (B F : Ctx) := FirstOrder.Term language B F .raw
private abbrev top {s : Kind} {B : Ctx} : FirstOrder.Term language (s::B) [] s := .bvar .here
private abbrev wk {B : Ctx} {s : Kind} (t : Kind) (x : FirstOrder.Term language B [] s) := x.weakenBound t

private def place {B F} (p : Pairing) (x y z : RT B F) : Formula language B F :=
  p.substitute (.map (VariableSubstitution.cons x (VariableSubstitution.cons y
    (VariableSubstitution.cons z VariableSubstitution.empty))) VariableSubstitution.empty)

def classPairs (p : Pairing) : PairTest :=
  .existsE .raw ((place p (wk .raw top) (wk .raw (wk .raw top)) top).conj
    (.rel .belongs (.cons top (.cons (wk .raw (wk .raw (wk .raw top))) .nil))))

private def mem {B F} (x y : RT B F) : Formula language B F := .rel .member (.cons x (.cons y .nil))

private def pairMembers {F : Ctx} : Form (.raw::.raw::.raw::.raw::F) :=
  (member (.fvar .here) (.fvar (.there .here))).iff
    ((Formula.equal (.fvar .here) (.fvar (.there (.there .here))) : Form _).disj
      (.equal (.fvar .here) (.fvar (.there (.there (.there .here))))))

def unorderedIn (F : Ctx) : Form F :=
  ((((pairMembers.forallFreeTop Kind.raw).existsFreeTop Kind.raw).forallFreeTop Kind.raw).forallFreeTop Kind.raw)

abbrev unorderedPairs := unorderedIn []

/-- Decode the first coordinate as the unique member common to all members of
the code. The union of those members consists of the two coordinates. -/
def coordinates : Pairing :=
  let u : RT [.raw,.raw,.raw,.raw] [] := top
  let x := wk .raw (top (s := Kind.raw) (B := [Kind.raw,Kind.raw]))
  let y := wk .raw (wk .raw (top (s := Kind.raw) (B := [Kind.raw])))
  let z := wk .raw (wk .raw (wk .raw (top (s := Kind.raw) (B := []))))
  .forallE .raw ((.iff (.forallE .raw ((mem top (wk .raw z)).imp (mem (wk .raw u) top))) (.equal u x) : Fml _).conj
    (.iff (.existsE .raw ((mem top (wk .raw z)).conj (mem (wk .raw u) top))) ((.equal u x : Fml _).disj (.equal u y))))

end LaverWA0.RawRelationCodes
