import Q5Bounds.Q5.Lower.Frontend.ForcingGraphGapFrame

/-! # The names for the two initial sections
The input has p ≺ image ≺ w ≺ q ≺ r. The graph E and its domain R have
already been introduced. We add L at p followed by W at w.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source.Forcing.Realize.Critical
open CodeInduction CodeInduction.Quot
open RawAccessibleNames (guard)
open Proof
open RawUnion (Idx lower)
open Uniform (inputScope)
open Graph (up)
open Stored (D)
variable {F : Ctx}

def sectionAt (a c : Idx F) : Form F := Formula.forallFreeTop (σ:=language) Kind.raw ((lit .here (up a)).iff
  ((lower .here (up c)).conj (guard top)))

def located (a c r : Idx F) := (lower a r).conj (sectionAt a c)

def initialP : Idx inputScope := .there (.there (.there (.there (.there (.there .here)))))
def initialW : Idx inputScope := .there (.there (.there (.there (.there .here))))
def initialMid : Idx inputScope := .there (.there (.there (.there .here)))
def initialQ : Idx inputScope := .there (.there (.there (.there (.there (.there (.there .here))))))
def initialR : Idx inputScope := .there (.there (.there .here))

abbrev before := Kind.raw :: Kind.raw :: inputScope
abbrev afterL := Kind.raw :: before
abbrev env := Kind.raw :: afterL

abbrev raise (a : Idx inputScope) : Idx env := up (up (up (up a)))
abbrev p : Idx env := raise initialP
abbrev w : Idx env := raise initialW
abbrev midPoint : Idx env := raise initialMid
abbrev q : Idx env := raise initialQ
abbrev r : Idx env := raise initialR
abbrev W : Idx env := .here
abbrev L : Idx env := up .here
abbrev E : Idx env := up (up .here)
abbrev R : Idx env := up (up (up .here))

abbrev first : Form afterL := located .here (up (up (up initialP))) (up (up (up initialR)))
abbrev second : Form env := located W w r
abbrev middle := first :: liftHyps .raw opened
abbrev scope := second :: liftHyps .raw middle

abbrev Ranks := D scope (twoNames E W R L) (2^253+2^251)

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early
end
