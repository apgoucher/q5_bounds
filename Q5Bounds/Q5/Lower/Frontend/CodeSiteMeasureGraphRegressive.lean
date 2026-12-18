import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureGraphAtomic
import Q5Bounds.Q5.Lower.Frontend.CodeSiteRankCollectionFinish

/-! # Regressive functions on the two literal arguments

The output witness is bounded by the current argument of the function.
This gives a representative in the old domain before the graph-entry
test descends to the cut. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open SetArithmetic (rename two three)
open GraphKit (depth)
open Force (Pf T Site pad tr edge)
open Atoms.EqLogic (memAt)
open Measure.Pinned (targetSite)
open Measure.Seed (regressiveAt)
open Prepared.Bearing.HeadSite (expanded)
open Collection (Domain Payment)
open Collection.Cross (Run ReadyRooms Down ShowsMember Guard downAll downImp upMem downAnd
  downEx downEntry downMem guardShows)
open private assigned linkedAt from Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureGraphAtomic
open private Listing.atomicAt from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankTrans
open private Force.trRename from Q5Bounds.Q5.Lower.Frontend.CodeSetForceProof

variable {n : Nat} {Γ : List (HF.Formula n)}
  {Ω : List (HF.Formula 1)} {α : Fin 19 → Fin n} {S W M L p x y a b : Fin n}

attribute [local irreducible] Force.tr memAt

private theorem witnessCondition :
    ShowsMember (andF (.mem 0 1) (entry 3 1 0) : HF.Formula 5) 0 1 (3*T) := by
  intro n Γ w p σ s vp _ yes
  have t := Decide.firstAt s.order vp (by decide) (by decide) yes
  rw [Listing.atomicAt] at t
  exact pad t (by decide)

theorem downRegressive : Down (regressiveAt (0 : Fin 3) 1) (35*T) := by
  intro n Γ α D S p c σ s pt ns yes
  have guard : Guard (andF (.mem 0 1) (entry 3 1 0) : HF.Formula 5) :=
    guardShows (j:=(0 : Fin 4)) witnessCondition (by decide)
  exact pad (Collection.Cross.downAll (downImp (upMem (r:=4) 0 1)
    (downEx guard (downAnd (downMem (r:=5) 0 1) (downEntry 3 1 0)
      (by decide)) (by decide))
    (by decide)) (by decide) s pt ns yes) (by decide)

private theorem pairAt (w : Site n) (p x y : Fin n) :
    tr w p (three x y x) (regressiveAt 0 1) = tr w p (two x y) (regressiveAt 0 1) := by
  change tr w p (three x y x) (rename (two 0 1) (regressiveAt 0 1)) = _
  rw [Force.trRename,SetArithmetic.two_map]
  rfl

theorem regressiveAtTransfer (run : Run) (rooms : ReadyRooms Ω) (paid : Payment Ω)
    (e : Force.extend α (expanded (target (site Ω))) Γ) (g : Domain Γ α W M L S)
    (v : Pf Γ (Force.valid (targetSite α) p) T)
    (l : Pf Γ (edge (targetSite α) p (α 13)) (4*T))
    (nx : Pf Γ (.mem x S) T) (ny : Pf Γ (.mem y S) T)
    (jx : Pf Γ (entry (α 5) x a) T) (jy : Pf Γ (entry (α 5) y b) T)
    (yes : Pf Γ (tr (targetSite α) p (two x y) (regressiveAt 0 1)) (80*T)) :
    Pf Γ (tr (targetSite α) p (two a b) (regressiveAt 0 1)) (270*T) := by
  rw [← pairAt] at yes ⊢
  exact run.send (σ:=three x y x) (τ:=three a b a) rooms paid e g v l
    (assigned nx ny) (linkedAt jx jy) (by decide) downRegressive (by decide) yes

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
end
