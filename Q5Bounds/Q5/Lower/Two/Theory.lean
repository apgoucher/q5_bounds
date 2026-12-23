-- Adapted from hzy’s two-superhuge/lean/Two/Theory.lean in hzyhhzy/laver-table-results.
import Q5Bounds.Q5.Lower.Superhuge

/-!
## Measures for the two successive unbounded quantifiers

Use the pointed order-type presentation. For ordinals κ < τ put
D = {x ⊆ τ | there is an ordinal λ ∈ x and an order isomorphism
f : λ ≅ x with f(κ) = λ}. The ambient axioms require a fine normal
κ-complete ultrafilter on D. All quantification is over sets.

In the ultrapower, normality identifies the seed with j''τ. Its
increasing enumeration is j restricted to τ, so the asserted equation
at jκ says exactly j(jκ) = τ. Conversely that same enumeration witnesses
the seed condition. This file fixes the syntax, without postulating
the existence of a measure in Lean.
-/

namespace Q5Bounds.Q5.Lower
open LaverWA0 WholenessProof
open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder

namespace Two
open VonNeumannArithmetic
open SetArithmetic (Form)
open Superhuge (both subset bijective uncountableCardinal ultrafilter fine complete normal)

variable {n : Nat}

def increasing (g : Fin n) : Form n :=
  .all (.all (.all (.all (.imp (entry g.succ.succ.succ.succ 3 1)
    (.imp (entry g.succ.succ.succ.succ 2 0) (both (.mem 3 2) (.mem 1 0)))))))

/-- An increasing bijection f from a member λ of s onto s, whose value
at κ is λ. For s ⊆ τ an ordinal, λ is itself an ordinal. -/
def orderType (s κ : Fin n) : Form n :=
  ex (andF (.mem 0 s.succ)
    (ex (andF (bijective 0 1 s.succ.succ)
       (andF (increasing 0) (entry 0 κ.succ.succ 1)))))

def domain (D κ τ : Fin n) : Form n :=
  .all (both (.mem 0 D.succ) (andF (subset 0 τ.succ) (orderType 0 κ.succ)))

def hugeAt (κ τ : Fin n) : Form n :=
  let measure : Form (n+2) :=
    andF (domain 1 κ.succ.succ τ.succ.succ) (andF (ultrafilter 0 1)
      (andF (fine 0 τ.succ.succ) (andF (complete 0 κ.succ.succ) (normal 0 τ.succ.succ))))
  andF (.mem κ τ) (andF (uncountableCardinal κ)
    (andF (uncountableCardinal τ) (ex (ex measure))))

open Q5Bounds.Theory (ordinalFormula)

/-- Arbitrarily high final images, always at the same critical point.
Here τ is the second image, and is not the intermediate image. -/
def cofinal (κ : Fin n) : Form n :=
  .all (.imp (ordinalFormula 0) (ex (andF (.mem 1 0) (hugeAt κ.succ.succ 0))))

/-- Unboundedly many critical points with unbounded 2-huge targets. -/
def unbounded : Form 0 :=
  .all (.imp (ordinalFormula 0) (ex (andF (.mem 1 0) (cofinal 0))))

end Two

def superTwoSentence : Sentence lang := pureSentence Two.unbounded

/-- ZFC with a proper class of 2-superhuge cardinals. -/
def ZFCsuperTwo : Theory lang := fun s => (PureZF s ∨ s = choice) ∨ s = superTwoSentence

end Q5Bounds.Q5.Lower
