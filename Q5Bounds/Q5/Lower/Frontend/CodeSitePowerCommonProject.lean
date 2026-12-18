import Q5Bounds.Q5.Lower.Frontend.CodeSitePowerCommonLinks
import Q5Bounds.Q5.Lower.Frontend.ForcingSignedOrder

/-! The cut of a full refinement lies below the cut of its parent
in the order chosen with the DC instance. -/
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

open Order.Compose (small)
open Transversal (assigned assignedMap assignedSize)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private Union.opening from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankUnionStageCutoff
variable {b g z h i σ j' : Fin n}

open GraphKit.Orders (carrierF edgeF cutF relationF)
open Prepared.Bearing.HeadSite.PinBuild (readCarrier rawOfMember)
open Prepared.Bearing.HeadSite.Five (cutOrder)
open private LowTag.Cut.readEdge from Q5Bounds.Q5.Lower.Frontend.CodeJointLowCompare
variable {C R κ N X D B T : Fin n}

theorem Region.projectEdge (Z : Region Γ w θ H b M) (S : Slice Γ θ β σ C R κ)
    (vy : Pf Γ (Force.valid w y) 512) (vv : Pf Γ (.mem v C) 512)
    (cx : Pf Γ (cutF x θ q) 512) (cy : Pf Γ (cutF y θ v) 512)
    (xy : Pf Γ (edge w x y) (2^239)) :
    Pf Γ (entry R q v) (2^240) := by
  let L := Force.valid w y
  let A := Order.describes carrierF w.carrier b
  let J := HF.Formula.mem θ b
  let Y := cutF y θ v
  let X := cutF x θ q
  let E := relationF b x y
  let P := Order.describes edgeF R θ
  have j := Force.addContext Γ (edge w x y)
  have k : Pf Γ E (2^239+5318) :=
    (LowTag.Cut.readEdge (w:=w) (Z.env.ground.equality.map j) (Z.table.map j)
      (q:=x) (s:=y) (get List.mem_cons_self)).inlineProof xy
  let Δ := E :: X :: Y :: J :: A :: L :: Γ
  have i : Force.extend id Γ Δ := Atoms.EqLogic.keep fun _ h =>
    .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ h)))))
  have a := Z.map i
  have raw := rawOfMember (Γ:=Δ) (B:=w.carrier) (s:=b) (p:=y)
    (get (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))))
    (get (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self))))))
  have ab := cutOrder (t:=θ) (s:=b) (x:=x) (y:=y) (a:=q) (b:=v)
    a.env.ground (pad a.lo.reg (by decide)) (pad a.hi.reg (by decide))
    (get (.tail _ (.tail _ (.tail _ List.mem_cons_self)))) (get List.mem_cons_self)
    raw (get (.tail _ List.mem_cons_self)) (get (.tail _ (.tail _ List.mem_cons_self)))
  have e := ab.inlineProof (Order.extra X (Order.extra Y (Order.extra J (Order.extra A (Order.extra L k)))))
  have l := e.inlineProof (Order.extra Y (Order.extra J (Order.extra A (Order.extra L cx))))
  have s := l.inlineProof (Order.extra J (Order.extra A (Order.extra L cy)))
  have r := ((s.inlineProof (Order.extra A (Order.extra L Z.lt))).inlineProof (Order.extra L Z.table.carrier)).inlineProof vy
  have diag := ap (readCarrier (B:=C) (s:=θ) (pad S.choice.carrier (by decide)) v).1 vv
  have write := Order.Compose.Joint.Ordinals.writeAt (D:=R) (s:=θ)
    (d:=2^239+2^158) (get (u:=P) List.mem_cons_self) (.tail P Z.pair)
    (pad (Order.extra P r) (by decide)) (pad (Order.extra P diag) (by decide))
  exact pad (write.inlineProof S.choice.edges) (by decide)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common
end

