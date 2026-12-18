import Q5Bounds.Q5.Lower.Frontend.CodeSitePowerCommonRegistered

/-! # Compatibility-free predensity statement

The row index, the projection and the deciding condition are all
ground objects. Joint extensions are absent from this demand. They
will be constructed from the height, the cut and the small edge.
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

def packet (w : Site n) (q y H j p a s : Fin n) : HF.Formula n :=
  andF (andF (.mem a H) (Force.valid w a))
    (andF (andF (edge w a p) (Force.valid w s))
      (andF (settled w j y s) (covers w q a s)))

def choose (w : Site n) (q y H j p : Fin n) : HF.Formula n :=
  ex (ex (packet ((w.map Fin.succ).map Fin.succ)
    q.succ.succ y.succ.succ H.succ.succ j.succ.succ p.succ.succ 1 0))

def rows (w : Site n) (q y u θ H : Fin n) : HF.Formula n :=
  let W := ((w.map Fin.succ).map Fin.succ).map Fin.succ
  .all (.all (.all ((Force.valid W 2).imp ((edge W 2 q.succ.succ.succ).imp
    ((HF.Formula.mem 1 u.succ.succ.succ).imp ((cutF 2 θ.succ.succ.succ 0).imp
      (choose W q.succ.succ.succ y.succ.succ.succ H.succ.succ.succ 1 0)))))))

def predense (w : Site n) (u θ H t y : Fin n) : HF.Formula n :=
  let W := w.map Fin.succ
  ex (andF (Force.valid W 0) (andF (edge W 0 t.succ)
    (rows W 0 y.succ u.succ θ.succ H.succ)))

theorem packetMap (f : Fin n → Fin m) :
    rename f (packet w q y H j p a s) =
      packet (w.map f) (f q) (f y) (f H) (f j) (f p) (f a) (f s) := by
  simp only [packet,Line.rename_and,settledMap,coversMap]
  rfl

theorem chooseMap (f : Fin n → Fin m) :
    rename f (choose w q y H j p) =
      choose (w.map f) (f q) (f y) (f H) (f j) (f p) := by
  simp only [choose,Line.rename_ex,packetMap]
  rfl

theorem rowsMap (f : Fin n → Fin m) :
    rename f (rows w q y u θ H) =
      rows (w.map f) (f q) (f y) (f u) (f θ) (f H) := by
  simp only [rows,rename,renCut,chooseMap]
  rfl

theorem predenseMap (f : Fin n → Fin m) :
    rename f (predense w u θ H t y) =
      predense (w.map f) (f u) (f θ) (f H) (f t) (f y) := by
  simp only [predense,Line.rename_ex,Line.rename_and,rowsMap]
  rfl

theorem packetSize (w : Site n) (q y H j p a s : Fin n) :
    depth (packet w q y H j p a s) ≤ 140 := by
  have o := settledSize w j y s
  have c := coversSize w q a s
  simp only [packet,depth_and,Force.valid,Atoms.EqLogic.edgeDepth,depth]
  omega

theorem chooseSize (w : Site n) (q y H j p : Fin n) :
    depth (choose w q y H j p) ≤ 150 := by
  rw [choose,depth_ex,depth_ex]
  exact (Nat.add_le_add_right (Nat.add_le_add_right (packetSize ..) 3) 3).trans (by decide)

theorem rowsSize (w : Site n) (q y u θ H : Fin n) :
    depth (rows w q y u θ H) ≤ 160 := by
  have c := dep_cut 2 θ.succ.succ.succ 0
  have r := chooseSize (((w.map Fin.succ).map Fin.succ).map Fin.succ)
    q.succ.succ.succ y.succ.succ.succ H.succ.succ.succ 1 0
  simp only [rows,depth,Force.valid,Atoms.EqLogic.edgeDepth]
  omega

theorem predenseSize (w : Site n) (u θ H t y : Fin n) :
    depth (predense w u θ H t y) ≤ 180 := by
  have h := rowsSize (w.map Fin.succ) 0 y.succ u.succ θ.succ H.succ
  simp only [predense,depth_ex,depth_and,depth,Force.valid,Atoms.EqLogic.edgeDepth]
  omega

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common
end
