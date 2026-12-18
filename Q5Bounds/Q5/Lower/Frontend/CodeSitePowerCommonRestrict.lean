import Q5Bounds.Q5.Lower.Frontend.CodeSitePowerCommonUnion
import Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseRight
import Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseFire

/-! # Lifting an ambient comparison at a regular head

Restrict the comparison to the smaller height. Its left endpoint is in
the level and its right endpoint is a restriction already, so both are
fixed. The resulting comparison is precisely the input to union.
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

open private Prepared.Bearing.HeadSite.Five.fixedLow
  from Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseRight
open Prepared.Bearing.HeadSite.Five (orderedStep)

private theorem fixedRight (h : Hit Γ (cutF r θ p) 24) :
    Pf Γ (cutF p θ p) 256 := by
  let P := HF.Formula.mem 0 p.succ
  let Q := Order.Compose.belongs 0 p.succ θ.succ
  have i := added P Γ
  have v : Pf (P :: Γ.map (rename Fin.succ)) P 0 := get List.mem_cons_self
  have t := (h.shiftCut i).was (w:=0) v
  have k : Hit (Q :: Γ.map (rename Fin.succ)) Q 0 := by
    have d := GraphKit.Orders.dep_in 0 θ.succ
    exact ⟨get List.mem_cons_self,by simp only [Q,Order.Compose.belongs,depth_and,depth]; omega⟩
  have u := (((done v).leftRight (done t.right.pf)).imp.leftRight (done k.left.pf).imp).all
  exact pad (u (small (dep_cut ..))) (by decide)

attribute [local irreducible] stepF regularF cutF Order.Compose.raw

private theorem restricted (Z : Region Γ w θ H b M)
    (lt : Pf Γ (.mem θ b) 0) (hi : Pf Γ (stepF g b r r) 0)
    (lo : Pf Γ (stepF g b a p) 0) (cut : Hit Γ (cutF r θ p) 24)
    (mem : Pf Γ (.mem a H) 48) : Pf Γ (stepF g θ a p) (2^158) := by
  let A := cutF a θ a
  let B := cutF p θ p
  let C := Order.Compose.raw p
  have i : Force.extend id Γ (C :: B :: A :: Γ) := comp (Force.addContext Γ A)
    (comp (Force.addContext _ B) (Force.addContext _ C))
  have l := Prepared.Bearing.HeadSite.Five.fixedLow Z.lo.ground (pad (ordOfReg Z.lo.reg) (by decide))
    (pad (inOfMem Z.lo.lev mem) (by decide))
  have k := rawCut cut (Order.Compose.unpack hi).right.right.left
  have z := Z.map i
  have u := orderedStep (g:=g) (s:=b) (t:=θ) (x:=a) (y:=p) (a:=a) (b:=p)
    z.env.ground (pad z.lo.reg (by decide)) (pad z.hi.reg (by decide))
    (carry i lt) (stepCarry i lo)
    ⟨get List.mem_cons_self,Order.Compose.small (depthRaw p)⟩
    ⟨get (.tail _ (.tail _ List.mem_cons_self)),Order.Compose.small (dep_cut ..)⟩
    ⟨get (.tail _ List.mem_cons_self),Order.Compose.small (dep_cut ..)⟩
  exact pad (((u.inlineProof (Order.extra B (Order.extra A k))).inlineProof
    (Order.extra A (fixedRight cut))).inlineProof l)
    (by decide)

theorem Region.joinHigh (Z : Region Γ w θ H b M) (hist : Pf Γ (history g b) 0)
    (hi : Pf Γ (stepF g b r r) 0) (lo : Pf Γ (stepF g b a p) 0)
    (cut : Hit Γ (cutF r θ p) 24) (mem : Pf Γ (.mem a H) 48) :
    Pf Γ (joint w r a) (2^201) := by
  let A := HF.Formula.mem θ b
  let B := stepF g θ a p
  have i := Force.addContext Γ A
  have j := comp i (Force.addContext _ B)
  have l := restricted (Z.map i) (get List.mem_cons_self) (stepCarry i hi)
    (stepCarry i lo) (cut.shiftCut i) (carry i mem)
  have u := (Z.map j).united (g:=g) (a:=a) (p:=p) (r:=r)
    (get (.tail _ List.mem_cons_self)) (Order.extra B (Order.extra A hist))
    (stepCarry j hi) (get List.mem_cons_self) (cut.shiftCut j)
  exact pad ((u.inlineProof l).inlineProof Z.lt) (by decide)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common
end
