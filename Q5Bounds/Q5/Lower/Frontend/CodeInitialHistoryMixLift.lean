import Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryMixFuse
import Q5Bounds.Q5.Lower.Frontend.CodeSitePowerCommonUnion

/-! # Amalgamating a condition with a stronger initial cut -/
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

open Prepared.Bearing.HeadSite.Five.HistoryTable (atOrdinal)
attribute [local irreducible] stepF regularF cutF history

private theorem synchronized (Z : Region Γ w θ H b M)
    (state : Hit Γ (Order.record g b r r) 0)
    (cut : Hit Γ (cutF r θ p) 24) (lt : Pf Γ (.mem θ b) 0)
    (low : Pf Γ (relationF θ a p) 5318) : Pf Γ (joint w r a) (2^226) := by
  let A := history g b
  let B := stepF g b r r
  let C := stepF g θ a p
  have i : Force.extend id Γ (C :: B :: A :: Γ) := comp (Force.addContext Γ A)
    (comp (Force.addContext _ B) (Force.addContext _ C))
  have older := Prepared.Bearing.HeadSite.PinBuild.historyCut
    (pad Z.hi.reg (by decide)) lt (pad state.left.pf (by decide))
  let X := history g θ
  have moved := atOrdinal (g:=g) (τ:=θ) (Γ:=X::Γ)
    (.tail _ Z.change) (pad (Order.extra X (ordOfReg Z.lo.reg)) (by decide))
    (get List.mem_cons_self) (pad (Order.extra X low) (by decide))
  have step := moved.inlineProof older
  have h := (Z.map i).fuse (g:=g) (a:=a) (p:=p) (r:=r) (carry i lt)
    (get (.tail _ (.tail _ List.mem_cons_self))) (get (.tail _ List.mem_cons_self))
    (get List.mem_cons_self) (cut.shiftCut i)
  exact pad (((h.inlineProof (Order.extra B (Order.extra A step))).inlineProof
    (Order.extra A state.right.pf)).inlineProof state.left.pf) (by decide)

private theorem jointOf (Z : Region Γ w θ H b M)
    (vr : Pf Γ (Force.valid w r) 512) (cut : Hit Γ (cutF r θ p) 24)
    (lt : Pf Γ (.mem θ b) 0) (low : Pf Γ (relationF θ a p) 5318) :
    Pf Γ (joint w r a) (2^226+48) := by
  have z := Z.upper.diagonal vr
  have i := added (Order.witness b r r) Γ
  have m := carry i low
  rw [renameRelation] at m
  refine z.elim (p:=joint w r a) (e:=2^226) ?_ (of_decide_eq_true rfl)
  rw [jointMap]
  exact done (synchronized (g:=0) (Z.map i) z.opened (cut.shiftCut i) (carry i lt) m)

theorem Region.jointAt {w₀ : Site n}
    (Z : Region Γ w θ H b M) (base : SiteAt Γ w₀.carrier w₀.order θ)
    (vr : Pf Γ (Force.valid w r) 512)
    (cut : Pf Γ (cutF r θ p) 512) (low : Pf Γ (Force.edge w₀ a p) (2^245)) :
    Pf Γ (joint w r a) (2^246) := by
  have W : PathName.Coverage.Region Γ w₀ θ H :=
    ⟨Z.lo,Z.env,Z.pair,Z.un,base⟩
  let P := HF.Formula.mem θ b
  let Q := cutF r θ p
  let R := Force.edge w₀ a p
  have i : Force.extend id Γ (R :: Q :: P :: Γ) :=
    Atoms.EqLogic.keep fun _ h => .tail _ (.tail _ (.tail _ h))
  have z := (W.map i).readEdge (q:=a) (s:=p) (get List.mem_cons_self)
  have c : Hit (R :: Q :: P :: Γ) (cutF r θ p) 24 :=
    ⟨get (.tail _ List.mem_cons_self),small (dep_cut ..)⟩
  have j := jointOf (Z.map i) (carryValid i vr) c
    (get (.tail _ (.tail _ List.mem_cons_self))) z
  exact pad (((j.inlineProof (Order.extra Q (Order.extra P low))).inlineProof (Order.extra P cut)).inlineProof Z.lt)
    (by decide)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common.GeneralMix
end
