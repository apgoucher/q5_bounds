import Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryRoster
import Q5Bounds.Q5.Lower.Frontend.CodeSitePowerCommonUnion

/-! # Projection and amalgamation at two given regular stages

Carrier and edge tables are taken from the actual upper site. No
assumption that this site is the last distinguished stage is needed. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common.GeneralMix
open GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion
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

/-- Structural data shared by restriction, union and lifting. -/
structure Region (Γ : List (HF.Formula n)) (w : Site n) (θ H b M : Fin n) : Prop where
  lo : CheckRank.Frame Γ θ H
  hi : CheckRank.Frame Γ b M
  env : Order.Compose.Joint.Ordinals.Inputs Γ
  pair : pairLaw n ∈ Γ
  un : Unions Γ
  table : SiteAt Γ w.carrier w.order b
  lt : Pf Γ (.mem θ b) 24

theorem Region.map (Z : Region Γ w θ H b M) (i : Force.extend f Γ Δ) :
    Region Δ (w.map f) (f θ) (f H) (f b) (f M) :=
  ⟨Z.lo.map i,Z.hi.map i,Z.env.map i,Graph.carryPair i Z.pair,Z.un.map i,
    Z.table.map i,carry i Z.lt⟩

/-- Reuse the single-site read, write and change-history lemmas. -/
theorem Region.upper (Z : Region Γ w θ H b M) : PathName.Coverage.Region Γ w b M :=
  ⟨Z.hi,Z.env,Z.pair,Z.un,Z.table⟩

theorem Region.change (Z : Region Γ w θ H b M) :
    Order.closed n Order.Change.law ∈ Γ := Z.upper.change

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common.GeneralMix
end
