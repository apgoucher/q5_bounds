import Q5Bounds.Q5.Lower.Frontend.CodeSitePowerCommon
import Q5Bounds.Q5.Lower.Frontend.ForcingJointUnionSupport

/-! # Joint extensions over an arbitrary regular head

A common history gives both the high diagonal and the refinement at
the head.  Form the union in the original ground model and use the
support bounds at the two regular levels. No special position in the
list of distinguished ordinals is used here.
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

/-- Structural data shared by restriction, union and lifting. -/
structure Region (Γ : List (HF.Formula n)) (w : Site n) (θ H b M : Fin n) : Prop where
  lo : CheckRank.Frame Γ θ H
  hi : CheckRank.Frame Γ b M
  env : Order.Compose.Joint.Ordinals.Inputs Γ
  pair : pairLaw n ∈ Γ
  un : Unions Γ
  table : Order.Frame Γ b w.carrier w.order
  lt : Pf Γ (.mem θ b) 24

theorem Region.map (Z : Region Γ w θ H b M) (i : Force.extend f Γ Δ) :
    Region Δ (w.map f) (f θ) (f H) (f b) (f M) :=
  ⟨Z.lo.map i,Z.hi.map i,Z.env.map i,Graph.carryPair i Z.pair,Z.un.map i,
    Z.table.map i,carry i Z.lt⟩

theorem jointMap (f : Fin n → Fin m) :
    rename f (joint w r a) = joint (w.map f) (f r) (f a) := by
  simp only [joint,Measure.Pinned.together,Line.rename_ex,Line.rename_and,
    Force.valid,Force.edge,Order.renameEntry,rename]
  rfl

open Atoms.Equation (makeSet openOne)

theorem Region.united (Z : Region Γ w θ H b M)
    (lt : Pf Γ (.mem θ b) 0) (hist : Pf Γ (history g b) 0)
    (hi : Pf Γ (stepF g b r r) 0) (lo : Pf Γ (stepF g θ a p) 0)
    (cut : Hit Γ (cutF r θ p) 24) :
    Pf Γ (joint w r a) (2^200+696) := by
  refine openOne (q:=joint w r a) (e:=2^200+648) (makeSet Z.pair r a)
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) ?_
  intro Ξ i h
  rw [jointMap]
  refine openOne (q:=joint (w.map Fin.succ) r.succ a.succ)
    (e:=2^200+600) ((Z.un.map i).give 0)
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) ?_
  intro Θ j u
  rw [jointMap]
  have k := comp i j
  have R := Z.map k
  have hs := carry k hist
  rw [renameHistory] at hs
  have s := stepCarry k hi
  have t := stepCarry k lo
  have support := Order.Compose.Joint.Ordinals.unionSupport (p:=1) (z:=0) R.env
    R.hi.reg (carry k lt) s t (carry j h) u
  have rev : Order.Compose.Joint.Reverse Θ θ.succ.succ :=
    R.env.reverse (pad (ordOfReg R.lo.reg) (by decide))
  exact Order.Compose.Joint.atHead ((w.map Fin.succ).map Fin.succ) R.table R.pair
    R.env.ground rev R.lo.reg R.hi.reg (carry k lt) hs s t (cut.shiftCut k).pf support

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common
end
