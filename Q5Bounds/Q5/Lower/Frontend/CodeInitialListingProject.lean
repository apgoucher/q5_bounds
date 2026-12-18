import Q5Bounds.Q5.Lower.Frontend.CodeInitialListingCoordinate
import Q5Bounds.Q5.Lower.Frontend.CodeInitialListingProgress
import Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryTruncation

/-! # Reading a legal prefix in the allocated table -/
set_option pp.maxSteps 1400
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename three)
open Force (Pf Site pad get ap carry comp checkAt edge carryEdge carryValid)
open DC.First
open HeadForcing.Dependent (History Link openEx)
open HeadForcing.Dependent.Transition
open GraphKit (depth)
open Q5Bounds.Theory (ordinalFormula)
open GroundRules (Ready)
open Atoms.EqLogic (eqAt)
open Coordinates (Selection carryLegal lowerLegal)
open Decide (carryCheck)
open private downBoth from Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryFunctional
variable {n d : Nat} {Γ : List (HF.Formula n)}
  {w : Site n} {q η Y B F S T t X p s v b i a j x z R I r : Fin n}

attribute [local irreducible] Q5Bounds.Choice.SetForcing.Atomic.translate

namespace Transfer

local notation "J" => (2^248+2^247+2^246)
local notation "J₁" => (2^248+2^247+2^246+2^242)

private theorem presentBelow (C : Short.Rules Γ w)
    (vq : Pf Γ (Force.valid w q) 512) (vr : Pf Γ (Force.valid w r) 512)
    (rq : Pf Γ (edge w r q) (2^241)) (h : Pf Γ (present w q j Y B F S) (2^248+2^247)) :
    Pf Γ (present w r j Y B F S) J := by
  let P := edge w r q
  have O : Force.Preorder (P :: Γ) w := C.O.map (Force.addContext Γ P)
  have sm := presentDepth.trans (by decide : 80 ≤ 140)
  have yes := descend (a:=ex resultF) O .arrow sm (Order.extra P vq)
    (Order.extra P vr) (get List.mem_cons_self) (Order.extra P h)
  exact pad (yes.inlineProof rq) (by have := presentDepth; omega)

private theorem linkBelow (C : Short.Rules Γ w)
    (vq : Pf Γ (Force.valid w q) 512) (vr : Pf Γ (Force.valid w r) 512)
    (rq : Pf Γ (edge w r q) (2^240+64)) (h : Pf Γ (Link w q s j x) 0) :
    Pf Γ (Link w r s j x) (2^241) := by
  let P := edge w r q
  have O : Force.Preorder (P :: Γ) w := C.O.map (Force.addContext Γ P)
  have yes := Short.belowLink O (Order.extra P vq)
    (Order.extra P vr) (get List.mem_cons_self) (Order.extra P h)
  exact pad (yes.inlineProof rq) (by decide)

/-- The challenge may be made at any later condition r. First open a
shorter legal history, then select the coincident prefix from the longer
history. All equalities are used at the resulting common condition. -/
theorem project (tab : Allocated Γ w I η q Y B F S T)
    (C : Short.Rules Γ w) (vq : Pf Γ (Force.valid w q) 512)
    (ord : Pf Γ (ordinalFormula η) 512) (paid : Ready Γ [coordinateRule])
    (u : UniquePick Γ w q Y B F S)
    (vp : Pf Γ (Force.valid w p) 512) (pq : Pf Γ (edge w p q) 0)
    (top : Pf Γ (checkAt I η) 512)
    (lt : Pf Γ (.mem a η) 512) (ci : Pf Γ (checkAt i a) 512)
    (ba : Pf Γ (.mem b a) 512) (cj : Pf Γ (checkAt j b) 512)
    (long : Pf Γ (legalAt w p s i Y B F S) (2^245))
    (vr : Pf Γ (Force.valid w r) 512) (rp : Pf Γ (edge w r p) (2^240))
    (hit : Pf Γ (Link w r s j x) 0)
    (yes : Pf Γ (present w q j Y B F S) (2^248+2^247)) :
    Pf Γ (Link w r T j x) (J₁+100000) := by
  have sm := presentDepth.trans (by decide : 80 ≤ 140)
  refine pad (regularEx (σ:=three T j x) (d:=J+36000) (e:=J₁+90000)
    C.O (by decide +kernel) ?_) (by decide)
  intro n₁ Γ₁ f₁ h₁ v vv v₁r accept
  have v₁p := chainJoin (C.O.map h₁) (carryValid h₁ vp) (carryValid h₁ vr) vv v₁r (carryEdge h₁ rp)
  have v₁q := chainJoin (C.O.map h₁) (carryValid h₁ vq) (carryValid h₁ vp) vv v₁p (carryEdge h₁ pq)
  have ok := carry h₁ yes
  rw [presentMap] at ok
  have y := presentBelow (C.map h₁) (carryValid h₁ vq) vv (pad v₁q (by decide)) ok
  refine pad (openEx (a:=resultF) (e:=J₁+86000) (C.O.map h₁) vv sm y ?_) (by have := presentDepth; omega)
  intro n₂ Γ₂ f₂ h₂ e y' ve ev next
  have h₁₂ := comp h₁ h₂
  have v₂ : Pf Γ₂ (Force.valid (w.map (f₂ ∘ f₁)) e) 512 := pad ve (by decide)
  rw [resultF,reindex,slotsMap] at next
  refine pad (openNext (e:=J₁+80000) (C.map h₁₂) v₂ next ?_) (by decide)
  intro n₃ Γ₃ f₃ h₃ d t vd de short chosen
  have k := comp h₁₂ h₃
  have k' := comp h₂ h₃
  have D := C.map k
  have dem := carryValid k' vv
  have dew := carryValid h₃ v₂
  have dv := chainJoin D.O dem dew vd de (carryEdge h₃ ev)
  have dp := chainJoin D.O (carryValid k vp) dem vd dv (carryEdge k' v₁p)
  have current := lowerLegal D (carryValid k vp) vd (pad dp (by decide)) (carryLegal k long)
  refine pad (Coordinates.select (e:=J₁+70000) D vd (carryCheck k ci) (carryCheck k cj)
    (pad (carry k ba) (by decide)) current ?_) (by decide)
  intro n₄ Γ₄ f₄ h₄ z s₀ x₀ vz zd L
  have all := comp k h₄
  have fromV := comp k' h₄
  have K := C.map all
  have vd₁ := carryValid h₄ vd
  have vv₁ := carryValid fromV vv
  have zv := chainJoin K.O vv₁ vd₁ vz zd (carryEdge h₄ dv)
  have zr := chainJoin K.O (carryValid all vr) vv₁ vz zv (carryEdge fromV v₁r)
  have zp := chainJoin K.O (carryValid all vp) (carryValid all vr) vz zr (carryEdge all rp)
  have zq := chainJoin K.O (carryValid all vq) (carryValid all vp) vz zp (carryEdge all pq)
  have seen := linkBelow K (carryValid all vr) vz (pad zr (by decide)) (Short.carryLink all hit)
  have long' := lowerLegal K (carryValid all vp) vz (pad zp (by decide)) (carryLegal all long)
  have ch := carryAt h₄ chosen
  rw [slotsMap] at ch
  have short' := (downBoth K vd₁ vz (pad zd (by decide)) (carryLegal h₄ short) ch).1
  have c := carry all ord
  rw [Order.Compose.renOrd] at c
  have L' := L.below K vz vz (pad (ap (K.O.refl z) vz) (by decide))
  have posted := entryAt (tab.map all) K (carryValid all vq) c (paid.map all)
    (u.map all) vz (pad zq (by decide)) (carryCheck all top) (carry all lt)
    (carryCheck all ci) (carry all ba) (carryCheck all cj) long' short' L' seen
  let P := edge (w.map (f₄ ∘ (f₃ ∘ (f₂ ∘ f₁)))) z (f₄ (f₃ (f₂ v)))
  have k₀ := Force.addContext Γ₄ P
  have ret := accept (comp fromV k₀) z (Order.extra P vz) (get List.mem_cons_self)
  rw [SetArithmetic.three_map] at ret
  exact pad ((ret (pad (Order.extra P posted) (by decide))).inlineProof zv) (by decide)

end Transfer

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName
end
