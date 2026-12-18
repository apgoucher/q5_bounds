import Q5Bounds.Q5.Lower.Frontend.CodeQuotDiagGraph
import Q5Bounds.Q5.Lower.Frontend.CodeQuotDiagPair

/-! # The class of diagonal codes is a bisimulation

Comprehend all codes of pairs (u,u). Every raw x has such a code by
pair formation. Uniqueness of the coordinates identifies the endpoints
of each edge, so the same member witnesses both matching conditions.
-/
noncomputable section
namespace Q5Bounds.Frontend.CodeInduction.Quot
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open Proof
variable {F : Ctx} {Γ : Assumptions F} {k d : Nat}

open Graph
open private fwd sym trans raiseRef from Q5Bounds.Q5.Lower.Frontend.CodeCoordOrder

namespace Diagonal
variable {c : C F} {x y : R F}

def predicate (F : Ctx) : Form (.raw :: F) :=
  (coord top top (nm (up .here)) : Form (.raw :: .raw :: F)).existsFreeTop Kind.raw

def law (c : C F) : Form F :=
  ((belongs top (.fvar (up c))).iff (predicate F)).forallFreeTop Kind.raw

theorem predicateRank (F : Ctx) : formulaRank (predicate F) = 8 := by
  rw [predicate,formulaRank_ex,rank_coord]
  rfl

def raise (h : Ref Γ (law c)) : Ref (liftHyps .raw Γ) (law (up c)) := raiseRef h

private theorem useLaw (h : Ref Γ (law c)) (q : Form (.raw :: F)) :
    Deduction (q :: liftHyps .raw Γ)
      ((belongs top (.fvar (up c))).iff (predicate F)) 16 1 := by
  have a : Deduction (q :: liftHyps .raw Γ) (law (up c)) 0 0 := .hyp (.there (raise h))
  unfold law at a
  apply (a.allE top).enlarge
  · simp only [formulaRank,rank_belongs,predicateRank]
    decide
  · exact le_rfl

private theorem onCode (x : R F) (h : Ref Γ (law c)) :
    Deduction (coord (nm (up x)) (nm (up x)) top :: liftHyps .raw Γ)
      ((edge c x x).weakenFree Kind.raw) 64 12 := by
  let q := coord (nm (up x)) (nm (up x)) top
  let Δ := q :: liftHyps .raw Γ
  have hq : Deduction Δ q 0 0 := .hyp .here
  let b := (coord top top (nm (up .here)) : Form (.raw :: .raw :: F))
  have e : Deduction Δ (predicate F) 16 1 := by
    apply (Deduction.exIBound b.abstractFreeTop (nm (up x)) hq).enlarge
    · rw [formulaRank_abstract]
      simp only [b,rank_coord]
      decide
    · exact le_rfl
  have w : Deduction Δ (coded c x x) 64 10 := by
    apply (hq.andI ((useLaw h q).backward.mp e)).enlarge
    · simp only [q,formulaRank,rank_belongs,predicateRank,rank_coord]
      decide
    · decide
  obtain ⟨a,r,t⟩ := w
  refine ⟨a.exIHere,?_,?_⟩
  · erw [rank_exIHere,codedRank]
    exact max_le r (by decide)
  · erw [height_exIHere]
    omega

theorem selfEdge (x : R F) (h : Ref Γ (law c)) (p : Deduction Γ (pairAll F) 6000 1600) :
    Deduction Γ (edge c x x) 6000 1610 := by
  have k := codeAt x x p
  unfold codeFor at k
  apply (k.exE (q := edge c x x) (onCode x h)).enlarge
  · simp only [edgeRank,rank_coord]
    decide
  · decide

abbrev same (x y : R F) : Form F := .equal (nm x) (nm y)

private theorem common (x y z : R F)
    (h : Deduction Γ (coord (nm x) (nm y) (nm z)) 16 1)
    (e : Deduction Γ ((coord top top (nm (up z))).existsFreeTop Kind.raw) 32 4) :
    Deduction Γ (same x y) 1100 1050 := by
  let q := coord top top (nm (up z))
  let Δ := q :: liftHyps .raw Γ
  have w : Deduction Δ q 0 0 := .hyp .here
  have t : Deduction Δ (coord (nm (up x)) (nm (up y)) (nm (up z))) 16 3 :=
    (h.lift .raw).weaken _
  have u := uniqueAt (Γ:=Δ) (up x) (up y) .here .here (up z)
  unfold determined at u
  have b := (u.mp t).mp w
  have l : Deduction Δ (same (up x) (up y)) 1100 1040 := by
    apply (trans b.left (sym b.right)).enlarge
    · simp only [formulaRank]
      decide
    · decide
  apply (e.exE (q := same x y) l).enlarge
  · simp only [rank_coord,formulaRank]
    decide
  · decide

theorem collapse (x y : R F) (h : Ref Γ (law c)) :
    Deduction Γ ((edge c x y).imp (same x y)) 1200 1100 := by
  let Δ := edge c x y :: Γ
  let Θ := coded c x y :: liftHyps .raw Δ
  have d : Deduction Δ ((coded c x y).existsFreeTop Kind.raw) 0 0 := .hyp .here
  have w : Deduction Θ (coded c x y) 0 0 := .hyp .here
  unfold coded at w
  have a : Deduction Θ (coord (nm (up x)) (nm (up y)) top) 16 1 := by
    apply w.left.enlarge
    · simp only [formulaRank,rank_coord,rank_belongs]
      decide
    · exact le_rfl
  have b : Deduction Θ (predicate F) 32 4 := by
    apply ((fwd (useLaw (.there (q := edge c x y) h) (coded c x y))).mp w.right).enlarge
    · simp only [formulaRank,rank_coord,rank_belongs,predicateRank]
      decide
    · decide
  have t := common (up x) (up y) .here a b
  apply (d.exE (q := same x y) t).intro.enlarge
  · simp only [formulaRank,codedRank,edgeRank]
    decide
  · decide

end Diagonal
end Q5Bounds.Frontend.CodeInduction.Quot
end
