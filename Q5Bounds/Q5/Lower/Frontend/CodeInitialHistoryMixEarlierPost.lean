import Q5Bounds.Q5.Lower.Frontend.CodeSitePowerShortEarlier
import Q5Bounds.Q5.Lower.Frontend.CodeHeadShortCompose
import Q5Bounds.Q5.Lower.Frontend.CodeHeadShortCone
import Q5Bounds.Q5.Lower.Frontend.CodeHeadShortMeet

/-! # Writing the comparisons of a mixed lower bound

An arc for a covered entry is witnessed by the mixed lower bound itself.
The arc to the starting condition follows by transitivity. -/
set_option pp.maxSteps 2500
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common.GeneralMix
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit (depth depth_rename)
open Force (Pf K Site get pad ap carry comp checkAt edge carryEdge carryValid)
open Atoms.EqLogic (eqAt memAt carryEq)
open Foundation (carryMem)
open GraphCollect.Assemble.Gap.Early.Index.DC.First
open Decide (carryCheck)
open GraphKit.Orders (cutF)
open HeadForcing HeadForcing.Dependent HeadForcing.Dependent.Transition
open Short (Admits Arc Earlier belowLink carryLink)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m} {A : QuotientRows.Args n}
  {p q z s i x j J X Y Z R B F T t b y a r v u : Fin n}

attribute [local irreducible] Q5Bounds.Choice.SetForcing.Atomic.translate checkAt

open private Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open Short (Rules Posts)

/-- Retain room for equality transport after publishing the ground pair. -/
private theorem linkAt (post : Posts Γ w p R x y) (C : Rules Γ w)
    (vp : Pf Γ (Force.valid w p) 512) (ca : Pf Γ (checkAt a x) 512)
    (cb : Pf Γ (checkAt b y) 512) : Pf Γ (Link w p R a b) ((2^248+2^247+2^241)) := by
  have sz : depth (Link w p R a b) ≤ 256 :=
    (Source.Forcing.Realize.Critical.forceDepth (entry (0:Fin 3) 1 2) p
      w.carrier w.order (three R a b)).trans (by decide +kernel)
  refine pad (Atoms.Equation.openOne (e:=(2^248+2^247+2^241)-48) (Order.makePairs C.pair x y)
    (of_decide_eq_true rfl) sz ?_) (by decide)
  intro Δ j pr
  refine pad (withCheck (d:=(2^248+2^247+2^241)-96) (C.checks.map j) 0
    (Order.room ((depth_rename ..).le.trans (sz.trans (by decide)))) ?_) (by decide)
  intro l Θ g k c cc
  rw [Line.rename_comp]
  unfold Link tr
  rw [Hierarchy.FirstHead.renameAtomic,SetArithmetic.three_map]
  have jk := comp j k
  have v := carryValid jk vp
  have pair : Pf Θ (VonNeumannArithmetic.ordered (g x.succ) (g y.succ) (g 0)) 0 := carry k pr
  have u := post jk (g 0) c pair cc
  have D := C.map jk
  have checked := Short.Inject.checkPair D.A D.E D.O D.pair D.zero D.uniq v
    (carryCheck jk ca) (carryCheck jk cb) (pad cc (by decide)) (pad pair (by decide))
  exact pad (HeadForcing.Dependent.Transition.link D.A D.O v checked (Decide.childMember D.A v u)) (by decide)

theorem startLink (C : Short.Rules Γ A.head) (high : Force.Preorder Γ A.w)
    (write : Short.Write Γ A.head A.w F A.θ B) (cone : Short.Cone Γ A.w y F)
    (vy : Pf Γ (Force.valid A.w y) 512) (vp : Pf Γ (Force.valid A.head p) 512)
    (cy : Pf Γ (cutF y A.θ p) 512) (ct : Pf Γ (checkAt t y) 512)
    (vq : Pf Γ (Force.valid A.head q) 512)
    (qp : Pf Γ (edge A.head q p) (2^239+18))
    (vz : Pf Γ (Force.valid A.w z) 512) (zf : Pf Γ (.mem z F) 512)
    (zy : Pf Γ (edge A.w z y) (2^244))
    (cz : Pf Γ (cutF z A.θ q) 512) (chk : Pf Γ (checkAt Z z) 512) :
    Pf Γ (Link A.head q B Z t) (2^249) := by
  let P : HF.Formula n := .mem y F
  have k := Force.addContext Γ P
  have arc : Arc (P::Γ) A.head A.w F A.θ q z y (2^248+1000000) := by
    refine ⟨Order.extra P zf, get List.mem_cons_self,
      ⟨q,Order.extra P cz,Order.extra P vq,Order.extra P (pad (ap (C.O.refl q) vq) (by decide))⟩,
      ⟨p,Order.extra P cy,Order.extra P vp,Order.extra P (pad qp (by decide))⟩,?_⟩
    intro m Δ f j r vr rz _
    have kj := comp k j
    exact pad (chainJoin (high.map kj) (carryValid kj vy) (carryValid kj vz)
      vr rz (carryEdge kj zy)) (by decide)
  have post : Posts (P::Γ) A.head q B z y := write k q z y (Order.extra P vq) arc
  have h := linkAt post (C.map k) (Order.extra P vq) (Order.extra P chk) (Order.extra P ct)
  exact pad (h.inlineProof (cone.start high vy)) (by decide)

theorem coveredLink (C : Short.Rules Γ A.head)
    (write : Short.Write Γ A.head A.w F A.θ B)
    (vq : Pf Γ (Force.valid A.head q) 512)
    (vr : Pf Γ (Force.valid A.head r) 512)
    (rq : Pf Γ (edge A.head r q) (2^240))
    (zf : Pf Γ (.mem z F) 512) (cz : Pf Γ (cutF z A.θ q) 512)
    (chk : Pf Γ (checkAt Z z) 512)
    (hx : Pf Γ (.mem x F) 512) (cx : Pf Γ (checkAt Y x) 512)
    (other : Admits Γ A.head A.θ r x (2^239))
    (eq : Pf Γ (eqAt A.head r b Y) 512)
    (cov : Pf Γ (covers A.w z r x) (2^244)) :
    Pf Γ (Link A.head r B Z b) (2^248+2^247+2^241+32) := by
  obtain ⟨p,c,v,l⟩ := other
  have arc : Arc Γ A.head A.w F A.θ r z x (2^248+1000000) := by
    refine ⟨zf,hx,⟨q,cz,vq,pad rq (by decide)⟩,⟨p,c,v,pad l (by decide)⟩,?_⟩
    intro m Δ f k t vt tz tr
    let P := covers (A.w.map f) (f z) (f r) (f x)
    have u := useCover (w:=A.w.map f) (q:=f z) (a:=f r) (s:=f x)
      (get (Γ:=P :: Δ) List.mem_cons_self) (Order.extra P vt)
      (Order.extra P tz) (Order.extra P tr)
    exact pad (u.inlineProof (carry k cov)) (by decide)
  have post : Posts Γ A.head r B z x := write (Force.sameContext Γ) r z x vr arc
  exact pad (MixedHistory.replace C.A vr (pad (ap (C.A.here.refl r Z) vr) (by decide))
    (pad (C.A.symmetry vr eq) (by decide)) (linkAt post C vr chk cx)) (by decide)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common.GeneralMix
end
