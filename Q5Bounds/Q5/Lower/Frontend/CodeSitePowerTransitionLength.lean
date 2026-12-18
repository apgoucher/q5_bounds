import Q5Bounds.Q5.Lower.Frontend.CodeHeadShortInjectLow
import Q5Bounds.Q5.Lower.Frontend.CodeHeadShortSupply
import Q5Bounds.Q5.Lower.Frontend.CodeHeadShortActive
import Q5Bounds.Q5.Lower.Frontend.CodeHeadBoundsCloseDeny

/-! # The length of a forced history is unique

A row found by totality for one domain belongs to the common history.
Reading it with the other domain recovers a second pair description.
The first coordinates agree on a refinement, ruling out any denial
of membership in the second domain.
-/
set_option pp.maxSteps 1800
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (two)
open GraphKit (depth)
open Force (Pf K Site get pad ap carry comp edge carryValid carryEdge)
open Atoms.EqLogic (eqAt memAt included)
open Foundation (carryMem)
open GraphCollect.Assemble.Gap.Early.Index.DC.First (chainJoin)
open HeadForcing
open HeadForcing.Dependent (History)
open HeadForcing.Dependent.Transition
open private lower from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankDown
variable {n : Nat} {Γ : List (HF.Formula n)} {w : Site n}
  {p q x y z u v i j X a : Fin n}

namespace Length

attribute [local irreducible] Q5Bounds.Choice.SetForcing.Atomic.translate memAt

private theorem oppose (C : Short.Rules Γ w)
    (vp : Pf Γ (Force.valid w p) 512) (vq : Pf Γ (Force.valid w q) 512)
    (qp : Pf Γ (edge w q p) (2^242)) (no : Pf Γ (Decide.notMem w p x j) 512)
    (uj : Pf Γ (memAt w q u j) (2^245))
    (row : Pf Γ (pairAt w q u v z) 0)
    (original : Pf Γ (pairAt w q x y z) (2^246+2^240)) :
    Pf Γ .bot (2^246+2^240+600) := by
  refine pad (Short.Inject.injectLow (e:=2^245+1000) C.A C.O vq row original ?_) (by decide)
  intro m Δ f e r vr rq same _
  have D := C.map e
  have vq' := carryValid e vq
  have rp := chainJoin D.O (carryValid e vp) vq' vr rq (carryEdge e qp)
  have ur := lower D.A vq' vr rq (carryMem e uj)
  have yes := Decide.transport D.A vr same (ap (D.A.here.refl r (f j)) vr) ur
  exact pad (Decide.denyMem vr rp (Decide.carryNotMem e no) yes) (by decide)

private theorem readRow (C : Short.Rules Γ w)
    (vp : Pf Γ (Force.valid w p) 512) (vq : Pf Γ (Force.valid w q) 512)
    (qp : Pf Γ (edge w q p) (2^241)) (no : Pf Γ (Decide.notMem w p x j) 512)
    (hist : Pf Γ (History w q j X a) (2^245))
    (mem : Pf Γ (memAt w q z a) (2^245))
    (pair : Pf Γ (pairAt w q x y z) (2^246)) :
    Pf Γ .bot (2^246+2^240+800) := by
  refine Normal.readHistory (e:=2^246+2^240+600) C.A C.O vq hist mem ?_
  intro m Δ f e s u v vs sq uj _ row
  have D := C.map e
  have vq' := carryValid e vq
  have vp' := carryValid e vp
  have sp := chainJoin D.O vp' vq' vs sq (carryEdge e qp)
  have h := carry e pair
  rw [Short.Inject.pairRename] at h
  let L := edge (w.map f) s (f q)
  have b := pairBelow (p:=f q) (q:=s) (w:=w.map f)
    (D.O.map (Force.addContext Δ L)) (Order.extra L vq') (Order.extra L vs)
    (get List.mem_cons_self) (Order.extra L h)
  exact oppose D vp' vs (pad sp (by decide)) (Decide.carryNotMem e no) uj row
    (pad (b.inlineProof sq) (by decide))

private theorem denial (C : Short.Rules Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (h₁ : Pf Γ (History w p i X a) (2^240)) (h₂ : Pf Γ (History w p j X a) (2^240))
    (xi : Pf Γ (memAt w p x i) (2^245)) (no : Pf Γ (Decide.notMem w p x j) 512) :
    Pf Γ .bot (2^246+2^240+1300) := by
  refine pad (Short.Origin.obtainValue (e:=2^246+2^240+1050) C vp xi h₁ ?_) (by decide)
  intro m Δ f e q y vq qp _ link
  refine pad (Short.openLink (e:=2^246+2^240+800) (C.map e) vq link ?_) (by decide)
  intro k Θ g l r z vr rq active pair
  have el := comp e l
  have D := C.map el
  have vp' := carryValid el vp
  have vq' := carryValid l vq
  have qp' := carryEdge l qp
  have rp := chainJoin D.O vp' vq' vr rq qp'
  let L := edge (w.map (g ∘ f)) r (g (f p))
  have h := refineHistory (p:=g (f p)) (q:=r) (w:=w.map (g ∘ f))
    (D.O.map (Force.addContext Θ L)) (Order.extra L vp') (Order.extra L vr)
    (get List.mem_cons_self) (Order.extra L (carryHistory el h₂))
  have m₀ := Decide.childMember D.A vr active
  exact readRow D vp' vr (pad rp (by decide)) (Decide.carryNotMem el no)
    (pad (h.inlineProof rp) (by decide)) (pad m₀ (by decide)) pair

theorem inclusion (C : Short.Rules Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (h₁ : Pf Γ (History w p i X a) 0) (h₂ : Pf Γ (History w p j X a) 0) :
    Pf Γ (included w p i j) (2^246+2^240+1500) := by
  refine pad (Normal.includeVia (cost:=2^246+2^240+1400) ?_) (by decide)
  intro m Δ f e t x vt tp active
  have member := Decide.childMember (C.A.map e) vt active
  unfold memAt
  refine pad (Decide.regular (d:=2^246+2^240+1300) (σ:=two x (f j))
    (C.A.map e) vt (.mem 0 1) (by decide) ?_) (by decide)
  intro k Θ g l q vq qt no
  rw [SetArithmetic.two_map] at no
  have el := comp e l
  have D := C.map el
  have vp' := carryValid el vp
  have vt' := carryValid l vt
  have tp' := carryEdge l tp
  have qp := chainJoin D.O vp' vt' vq qt tp'
  have first := refineHistory D.O vp' vq (pad qp (by decide)) (carryHistory el h₁)
  have second := refineHistory D.O vp' vq (pad qp (by decide)) (carryHistory el h₂)
  have mt := carryMem l member
  have xi := lower D.A vt' vq qt mt
  exact denial (x:=g x) D vq (pad first (by decide)) (pad second (by decide))
    (pad xi (by decide)) no

end Length

/-- Two forced sequence predicates for the same graph have equal domains. -/
theorem historyLength (C : Short.Rules Γ w)
    (vp : Pf Γ (Force.valid w p) 512)
    (h₁ : Pf Γ (History w p i X a) 0) (h₂ : Pf Γ (History w p j X a) 0) :
    Pf Γ (eqAt w p i j) (2^246+2^241) := by
  have left := Length.inclusion C vp h₁ h₂
  have right := Length.inclusion C vp h₂ h₁
  let Δ := included w p j i :: included w p i j :: Γ
  have e : Force.extend id Γ Δ := Atoms.EqLogic.keep fun _ h => .tail _ (.tail _ h)
  have both : Pf Δ (eqAt w p i j) (2^241+30) :=
    Atoms.EqLogic.merge (p:=p) (x:=i) (y:=j) (w:=w) (C.A.map e).expand (carryValid e vp)
      (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  apply ((both.impI.impI.mp left).mp right).enlarge _ (by decide)
  have l := Atoms.EqLogic.inclDepth w p i j
  have r := Atoms.EqLogic.inclDepth w p j i
  have a := Atoms.EqLogic.eqDepth w p i j
  simp only [price,depth,K]
  omega

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common
end
