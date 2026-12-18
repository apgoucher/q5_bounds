import Q5Bounds.Q5.Lower.Frontend.CodeSiteRankChoiceRow
import Q5Bounds.Q5.Lower.Frontend.CodeSiteRankUnionCompress

/-! # Inserting a selected point

At the common low stage, form the singleton label and ordered pair.
Write the full first-hit test for that point to the filtered table
and activate the new entry using the actual refinement. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two)
open GraphKit (depth depth_and depth_ex depth_rename)
open Order.Compose (Hit Goal done level)
open Force (Pf K T Site named get ap pad carry comp)
open Decide
open Decide.CheckSeparation (describe takeTest useFilter carryDescription)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d h : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m} {Ω : List (HF.Formula 1)}
  {W κ L b M U x y c p : Fin n} {q : HF.Formula n}

open Prepared.Tag
open Prepared.Bearing.HeadSite (expanded)
open Measure.Pinned (targetSite)
open Force (Bundle tr)
open private Line.downF Line.powersF Line.commonF Line.omegaF
  from Q5Bounds.Q5.Lower.Frontend.CodeRegion

open Force (valid edge carryValid carryEdge N)
open Atoms.EqLogic (eqAt memAt carryEq)
open SetArithmetic (three)
variable {s r t z u v a b j : Fin n} {α : Fin 19 → Fin n}

open Foundation (carryMem)
open Atoms.EqLogic (carryActive)
open Force (carryTr)

namespace Transversal
variable {A B C X Y Z : Fin n}

open Source.Forcing.Realize.Selector (selectorF selectorDepth hitF possibleF)
open Q5Bounds.Choice.SetForcing (atomic)
open Q5Bounds.Choice.SetForcing.Atomic (five)
open private Union.single from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankUnionFilterRead
variable {σ : Fin 5 → Fin n} {J R H S : Fin n} {Q : HF.Formula n}

variable {θ : Fin n}

theorem put (a : BoundedName.Table Γ selection σ J C)
    (lo : Pf Γ (.mem r J) 0) (o : Pf Γ (VonNeumannArithmetic.ordered x c r) 0)
    (tag : Pf Γ (doubleton t t c) 0) (sel : Pf Γ (row σ x t) d) :
    Pf Γ (.mem r C) (d+300) := by
  have test : Goal Γ (selection.atRow σ r) (d+140) := by
    unfold BoundedName.Test.atRow
    simp only [selection,selectorShape,Line.rename_ex,partsMap]
    refine Goal.witness (d:=d+128) c ?_
    simp only [Line.rename_ex]
    refine Goal.witness (d:=d+116) x ?_
    rw [Line.rename_ex]
    refine Goal.witness (d:=d+104) t ?_
    simp only [partsMap]
    exact ((done o).leftRight ((done tag).leftRight (done sel))).raise (by omega)
  have sm : depth (selection.atRow σ r) ≤ 430 := by
    rw [BoundedName.Test.atRow,depth_rename]
    exact selection.size.trans (by decide)
  exact pad (a.put lo (test sm)) (by omega)

theorem activate (st : Union.Stage Γ α B θ J) (a : BoundedName.Table Γ selection σ J C)
    (lx : Pf Γ (.mem x J) 0) (lt : Pf Γ (.mem t J) 0)
    (vp : Pf Γ (Force.valid (targetSite α) p) 512)
    (vt : Pf Γ (Force.valid (targetSite α) t) 512)
    (l : Pf Γ (Force.edge (targetSite α) p t) (2^239))
    (sel : Pf Γ (row σ x t) d) :
    Pf Γ (Atoms.EqLogic.active (targetSite α) p x C) (max d (2^240)+2^222) := by
  have small := (Atoms.EqLogic.activeDepth (targetSite α) p x C).trans (by decide : 86 ≤ 430)
  refine pad (Union.makeRow (d:=max d (2^240)+500) st lx lt small ?_) (by omega)
  intro m Δ f i c r g o mem
  have s := carry i sel
  rw [rowMap] at s
  have b := Graph.entryIntro o (put (a.map i) mem o g s)
  have q := Filter.activateAt (d:=max d (2^240)+400) (carryValid i vp) (carryValid i vt)
    (carryEdge i l) g (pad b (by omega)) (by omega)
  exact pad q (by omega)

end Transversal

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing
end
