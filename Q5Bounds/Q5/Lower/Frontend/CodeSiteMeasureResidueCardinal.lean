import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureResidueFinish

/-! # The initial ordinal at the second check

Only ordinality and initiality are transferred through the cut.
An ordinal above κ contains the same set of natural numbers as κ.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open GraphKit (depth)
open Measure.Pinned (targetSite validAt)
open Prepared.Bearing.HeadSite (expanded)
open Force (Pf T get pad comp carry checkAt named tr Bundle)
open private Listing.basis from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankDown
open private Force.trRename from Q5Bounds.Q5.Lower.Frontend.CodeSetForceProof

variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {ps : List (HF.Formula 5)} {f : Fin n → Fin m} {α : Fin 19 → Fin n}
  {B W M L H k z J s j : Fin n} {t : Fin 6 → Fin n} {ρ : Fin 7 → Fin n}

attribute [local irreducible] Force.tr Force.checkAt

open Superhuge (subset both)
open Two (domain orderType)
open Force (edge carryValid carryEdge carryTr)
open Atoms.EqLogic (memAt eqAt active carryEq carryActive)
open Collection.Cross (Run ReadyRooms Boxes Up Down)
variable {x y p q S u : Fin n}

attribute [local irreducible] memAt eqAt

open Q5Bounds.Theory (ordinalFormula transitiveFormula)
open Superhuge (uncountableCardinal bijective)
open Checked.Card (initial numbersBelow)
namespace Larger
open Measure (Pr take specialize move)
open Collection.Cross (upMem downMem upEx downNot downImp downAnd)

def claim (k : Fin n) : HF.Formula n := andF (ordinalFormula k) (Checked.Card.initial k)

def BijUp : Prop := Up (bijective (0 : Fin 5) 1 2) (60*T)

private theorem transitive (k : Fin n) : Down (transitiveFormula k) (9*T) :=
  Down.raise (Collection.Cross.downAll (downImp (upMem 0 k.succ)
    (Collection.Cross.downAll (downImp (upMem 0 (1 : Fin (n+2)))
      (downMem 0 k.succ.succ) (of_decide_eq_true rfl)) (of_decide_eq_true rfl))
      (of_decide_eq_true rfl)) (of_decide_eq_true rfl)) (by decide)

theorem ordinal (k : Fin n) : Down (ordinalFormula k) (10*T) :=
  Down.raise (downAnd (transitive k) (Collection.Cross.downAll
    (downImp (upMem 0 k.succ) (transitive 0) (of_decide_eq_true rfl)) (of_decide_eq_true rfl))
      (of_decide_eq_true rfl)) (by decide)

theorem downward (bij : BijUp) : Down (claim (0 : Fin 3)) (61*T) :=
  Down.raise (downAnd (ordinal (0 : Fin 3)) (Collection.Cross.downAll
    (downImp (upMem 0 (1 : Fin 4))
      (downNot (upEx bij (by decide +kernel)) (by decide +kernel))
      (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide)

theorem project : Pr [uncountableCardinal (0 : Fin 3)] (claim 0) 72 := by
  have h : Pr [uncountableCardinal (0 : Fin 3)] (uncountableCardinal 0) 0 :=
    take List.mem_cons_self
  exact (h.left (by decide +kernel)).andI
    ((h.right (by decide +kernel)).right (by decide +kernel)) (by decide +kernel)

def facts : List (HF.Formula 7) := [uncountableCardinal 1, .mem 1 2, claim 2]

theorem above : Pr facts (numbersBelow 2) 160 := by
  have k : Pr facts (uncountableCardinal 1) 0 := take List.mem_cons_self
  have h : Pr facts (numbersBelow 1) 48 :=
    (k.right (by decide +kernel)).left (by decide +kernel)
  let P : HF.Formula 8 := andF (.mem 0 2) (.all (both (.mem 0 1) (number 0)))
  let Ξ := P :: facts.map (rename Fin.succ)
  have w : Pr Ξ P 0 := take List.mem_cons_self
  have e : Pr Ξ (.mem 2 3) 0 := take (.tail _ (.tail _ List.mem_cons_self))
  have c : Pr Ξ (claim 3) 0 := take (.tail _ (.tail _ (.tail _ List.mem_cons_self)))
  have t : Pr Ξ (transitiveFormula 3) 48 :=
    (c.left (by decide +kernel)).left (by decide)
  have incl : Pr Ξ (subset 2 3) 51 := Measure.ap (specialize t 2 (by decide)) e
  have m : Pr Ξ (.mem 0 3) 54 :=
    Measure.ap (specialize incl 0 (by decide)) (w.left (by decide +kernel))
  let Q : HF.Formula 9 := andF (.mem 0 4) (.all (both (.mem 0 1) (number 0)))
  have a : Pr Ξ (ex Q) 90 :=
    Deriv.exI 0 (m.andI (w.right (by decide +kernel)) (by decide +kernel)) (by decide +kernel)
  exact Measure.pad (h.exE (q:=numbersBelow 2) a (by decide +kernel) (by decide +kernel)) (by decide)

theorem combine : Pr facts (uncountableCardinal 2) 220 := by
  have h : Pr facts (claim 2) 0 := take (.tail _ (.tail _ List.mem_cons_self))
  exact Measure.pad ((h.left (by decide +kernel)).andI
    (above.andI (h.right (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide)

end Larger

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
end
