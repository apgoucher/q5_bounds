import Q5Bounds.Q5.Lower.Frontend.CodeSitePowerCommonLift

/-! # The regular-head lifting rules in the target context

Both ordinal inductions and the history change rule are already
registered, so the lifting step introduces no additional site tests.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Order.Compose (Hit Goal done bounded)
open Force (Pf K Site get ap pad carry comp edge carryEdge carryValid)
open Atoms.EqLogic (eqAt memAt carryEq carryActive)
open Foundation (carryMem)
open Decide
open Measure.Pinned (targetSite)
open Prepared.Bearing.HeadSite (expanded)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m} {Ω : List (HF.Formula 1)}
  {U W M x y c p j q a l H s t r v u θ β : Fin n} {α : Fin 19 → Fin n}
local notation "op" => VonNeumannArithmetic.ordered

open Q5Bounds.Frontend.SetProof.Order
open Order.Compose
open GraphKit.Orders (cutF stepF regularF dep_cut dep_step dep_relation relationF)
open Atoms.Equation (Unions)
open Measure.Pinned (joint)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {b g z : Fin n}

open Order.Compose.Joint.Ordinals (headClosed)
open private Prepared.Bearing.HeadSite.Five.ordinalRule
  from Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseFour

theorem registered (e : Force.extend α (expanded (target (site Ω))) Γ)
    (lo : CheckRank.Frame Γ θ H) (hi : CheckRank.Frame Γ (α 11) M)
    (O : Order.Frame Γ (α 11) (α 14) (α 15)) (lt : Pf Γ (.mem θ (α 11)) 24) :
    Region Γ (targetSite α) θ H (α 11) M ∧ Order.closed n Order.Change.law ∈ Γ := by
  let Λ := Prepared.Bearing.HeadSite.Five.initial (site Ω)
  have c := (headClosed (setupTheory Λ)).map e
  have left := Prepared.Bearing.HeadSite.Five.ordinalRule
    (r:=GroundRules.left) (endowed Ω) (.tail _ List.mem_cons_self)
  have right := Prepared.Bearing.HeadSite.Five.ordinalRule
    (r:=GroundRules.right) (endowed Ω) (.tail _ (.tail _ List.mem_cons_self))
  have laws : Order.Compose.Joint.Ordinals.Inputs Γ :=
    ⟨lo.ground,c _ (setupExt _),c _ (setupKept left),c _ (setupKept right)⟩
  have change : closedAtInput Order.Change.law ∈ setupTheory Λ :=
    inputKept (.tail _ (.tail _ (.tail _ List.mem_cons_self)))
  exact ⟨⟨lo,hi,laws,c _ (inputPairing _),c _ (unionAtInput _),O,lt⟩,c _ change⟩

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common
end
