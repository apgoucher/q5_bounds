import Q5Bounds.Q5.Lower.Frontend.CodeVerifierDecision
import Q5Bounds.Q5.Lower.Frontend.CodePreparedPack

/-! # Introducing the three witnesses of a numeral decision -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Decide
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Q5Bounds.Choice.SetForcing
open Superhuge.GroundTransfer
open SetArithmetic (rename two three)
open GraphKit (depth depth_rename depth_and depth_ex)
open Atoms.EqLogic (memAt eqAt active carryActive carryEq)
open Force

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {w : Site n} {p x t y a U z q : Fin n} {f : Fin n → Fin m}

open Prepared (closeBlock shiftSlots telescope)
open private Prepared.one Prepared.both from Q5Bounds.Q5.Lower.Frontend.CodePreparedPack
open private Force.mapSelection from Q5Bounds.Q5.Lower.Frontend.CodeVerifierDecision
open private Force.selectionDepth from Q5Bounds.Q5.Lower.Frontend.CodeExtractDecision
open private renameId from Q5Bounds.Q5.Lower.Frontend.CodeSetBlock
open private Line.rename_ex from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

theorem renameDecision (f : Fin n → Fin m) (w : Site n) (p x : Fin n) :
    rename f (decision w p x) = decision (w.map f) (f p) (f x) := by
  rw [decision,Line.rename_ex,Line.rename_ex,Line.rename_ex,Force.mapSelection]
  rfl

theorem pack (v : Pf Γ (valid w t) d) (l : Pf Γ (edge w t p) d)
    (num : Pf Γ (number a) d) (c : Pf Γ (checkAt y a) d) (live : Pf Γ (named w y) d)
    (eq : Pf Γ (eqAt w t x y) d) :
    Pf Γ (decision w p x) (d+156) := by
  let h : Fin (n+3) → Fin n := Fin.cases t (Fin.cases y (Fin.cases a id))
  let g := shiftSlots n 3
  let body := selection (w.map g) (g p) (g x) 0 1 2
  have cap : price (selection w p x t y a) ≤ K := by
    have s := Force.selectionDepth w p x t y a
    unfold K price
    omega
  have sel : Pf Γ (rename h body) (d+120) := by
    rw [show body = selection (w.map g) (g p) (g x) 0 1 2 from rfl,Force.mapSelection]
    exact Prepared.both (Prepared.one v) (Prepared.both (Prepared.one l)
      (Prepared.both (Prepared.one num) (Prepared.both (Prepared.one c)
        (Prepared.both (Prepared.one live) (Prepared.one eq))))) cap
  have sm : price (decision w p x) ≤ K := by
    have := decisionDepth w p x
    unfold K price
    omega
  have r := closeBlock (r:=n) (m:=3) (f:=h) (u:=body) sel sm
  rw [show h ∘ shiftSlots n 3 = id from rfl,renameId] at r
  exact r

end Q5Bounds.Frontend.SetProof.Decide
end
