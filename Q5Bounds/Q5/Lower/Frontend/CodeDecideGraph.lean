import Q5Bounds.Q5.Lower.Frontend.CodeDecideChecks

/-! # Recovering a child from a single good check graph -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Decide
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Q5Bounds.Choice.SetForcing
open Superhuge.GroundTransfer
open SetArithmetic (rename two three)
open GraphKit (depth depth_rename depth_and depth_ex)
open Atoms.EqLogic (memAt eqAt carryActive carryEq)
open Force

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {w : Site n} {p x t y a U z q : Fin n} {f : Fin n → Fin m}

open Q5Bounds.Theory
open private Q5Bounds.Theory.StructuralRecursion.goodFormula
  from Q5Bounds.Theory.StructuralRecursion

namespace Graph
variable {g b c u : Fin n}

def op : HF.Formula 2 := ex (andF (empty 0) (ordered 2 0 1))

def good (g : Fin n) := Q5Bounds.Theory.StructuralRecursion.goodFormula op g

def tag (u t : Fin n) := ex (andF (empty 0) (ordered u.succ 0 t.succ))

def value (g b t : Fin n) := ex (andF (entry g.succ b.succ 0) (tag 0 t.succ))

def reason (g a t : Fin n) := ex (andF (.mem 0 a.succ) (value g.succ 0 t.succ))

def firstRow (g a z : Fin n) : HF.Formula n :=
  .all (.imp (.mem 0 z.succ) (reason g.succ a.succ 0))

def secondRow (g a z : Fin n) : HF.Formula n :=
  .all (.imp (.mem 0 a.succ) (ex (andF (entry g.succ.succ 1 0)
    (.all (.imp (tag 1 0) (.mem 0 z.succ.succ.succ))))))

def rows (g a z : Fin n) := andF (firstRow g a z) (secondRow g a z)

theorem goodEq (g : Fin n) : good g =
    .all (.all (.imp (entry g.succ.succ 1 0) (rows g.succ.succ 1 0))) := rfl

theorem entryEq (f : Fin n → Fin m) (g a z : Fin n) :
    rename f (entry g a z) = entry (f g) (f a) (f z) := rfl

theorem orderedEq (f : Fin n → Fin m) (a b t : Fin n) :
    rename f (ordered a b t) = ordered (f a) (f b) (f t) := rfl

theorem goodMap (f : Fin n → Fin m) (g : Fin n) :
    rename f (good g) = good (f g) := rfl

open private Line.rename_ex Line.rename_and Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

theorem checkEq (y a : Fin n) :
    checkAt y a = ex (andF (good 0) (entry 0 a.succ y.succ)) := by
  rw [checkAt,GraphKit.Checks.formula,GraphKit.computation,Line.rename_comp,Line.rename_comp,
    SetArithmetic.two_map,SetArithmetic.two_map]
  change rename (two a y) (ex (andF (good 0) (entry 0 1 2))) = _
  rw [Line.rename_ex,Line.rename_and,goodMap,entryEq]
  rfl

end Graph

end Q5Bounds.Frontend.SetProof.Decide
end
