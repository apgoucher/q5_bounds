import Q5Bounds.Q5.Lower.Frontend.CodeSiteRankUnionFilterWrite
import Q5Bounds.Q5.Lower.Frontend.CodeSiteRankUnionProjectionRow
import Q5Bounds.Q5.Lower.Frontend.CodeSiteRankUnionSpec
import Q5Bounds.Q5.Lower.Frontend.CodeJointFilterAccept

/-! # Represent a chain by the row labelled by its common projection -/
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

namespace Union
open Atoms.EqLogic (active)

open Atoms.EqLogic (carryActive activeDepth)
variable {θ J : Fin n}

theorem Rows.compress (rows : Rows Γ (targetSite α) u J z)
    (st : Stage Γ α u θ J) (h : Universe Γ α U W M)
    (l : Inside Γ (targetSite α) (α 12) u (57+2^120)) :
    Compress Γ (targetSite α) u z := by
  intro m Δ f i t v a vt first second
  have D := (h.map i).data
  have y := (l.map i).child D first
  have live := (y.child D second).live
  have stage := st.map i
  have sz : depth (Atoms.EqLogic.active (targetSite (f ∘ α)) t a (f z)) ≤ 430 :=
    (activeDepth ..).trans (by decide)
  refine pad (project (d:=2^242) stage D.high vt first second sz ?_) (by decide)
  intro k Ξ g j s low guard vs ts left right
  have rz := (rows.map i).map j
  have small := (depth_rename g _).le.trans sz
  refine pad (makeRow (d:=2^241) (stage.map j) low guard small ?_) (by decide)
  intro k' Θ f' j' c r tag ordered mem
  have n := Foundation.carryName (comp j j') live
  have ok := (rz.map j').put (d:=2^225) mem (pad ordered (by decide))
    (pad tag (by decide)) (pad (carryValid j' vs) (by decide))
    (pad n (by decide)) (pad (carryActive j' left) (by decide))
    (pad (carryActive j' right) (by decide))
  have entry := Graph.entryIntro ordered ok
  have top := carryValid (comp j j') vt
  have low' := carryValid j' vs
  have le := carryEdge j' ts
  have res := Filter.activateAt top low' (pad le (by decide)) tag
    (pad entry (by decide : _ ≤ 2^240+2)) le_rfl
  exact pad res (by decide)

end Union

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing
end
