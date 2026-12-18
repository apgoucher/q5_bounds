import Q5Bounds.Q5.Lower.Frontend.CodeCoordOrder
import Q5Bounds.Q5.Lower.Frontend.CodeQuotient

/-! # Ordered-pair formation and uniqueness at variable arguments -/
noncomputable section
namespace Q5Bounds.Frontend.CodeInduction.Quot
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open Proof
variable {F : Ctx} {Γ : Assumptions F} {k d : Nat}

namespace Graph

private abbrev inc (x : R F) : R (.raw :: F) := .there x
def codeFor (x y : R F) : Form F :=
  (coord (nm (inc x)) (nm (inc y)) top).existsFreeTop Kind.raw

theorem codeAt (x y : R F) (h : Deduction Γ (pairAll F) 6000 d) :
    Deduction Γ (codeFor x y) 6000 (d+2) := by
  have a : Deduction Γ ((codeFor (inc x) .here).forallFreeTop Kind.raw) 6000 (d+1) := by
    unfold pairAll at h
    apply (h.allE (nm x)).enlarge
    · simp only [formulaRank_all,formulaRank_ex,rank_coord]
      decide
    · exact le_rfl
  apply (a.allE (nm y)).enlarge
  · simp only [codeFor,formulaRank_ex,rank_coord]
    decide
  · exact le_rfl

def determined (x y a b z : R F) : Form F :=
  (coord (nm x) (nm y) (nm z)).imp ((coord (nm a) (nm b) (nm z)).imp
    ((Formula.equal (nm x) (nm a)).conj (.equal (nm y) (nm b))))

open private decode from Q5Bounds.Q5.Lower.Frontend.CodeCoordOrder

/-- This is the open deduction behind `pairUnique_cost`, used at the
current arguments before the five universal introductions. -/
theorem uniqueAt (x y a b z : R F) : Deduction Γ (determined x y a b z) 1024 1029 :=
  (decode x y a b z).enlarge (by decide) (by decide)

end Graph

namespace Input
open Source.Forcing.Realize.Critical
open Q5Bounds.Q5.Lower.GraphKit

theorem pairsAtContext :
    Deduction context (.fromSentence RawRelationCodes.unorderedPairs) 5961 108 :=
  test (t := Test.pairs) (List.mem_append_left _ (.head _))

theorem pairsAdd (h : Deduction Γ (.fromSentence RawRelationCodes.unorderedPairs) 5961 d) :
    Deduction (add Γ) (.fromSentence RawRelationCodes.unorderedPairs) 5961 (d+2) := by
  cases F <;> exact (h.lift .raw).weaken _

theorem pairsInside : Deduction (inside context) (.fromSentence RawRelationCodes.unorderedPairs)
    5961 116 :=
  ((pairsAdd (pairsAdd (pairsAdd pairsAtContext))).weaken _).weaken _

end Input
end Q5Bounds.Frontend.CodeInduction.Quot
end
