import Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryCoordinate
import Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryFunctional
import Q5Bounds.Q5.Lower.Frontend.CodeHeadBoundsPairSame
import Q5Bounds.Q5.Lower.Frontend.CodeHeadBoundsCloseDeny
import Q5Bounds.Q5.Lower.Frontend.CodeHeadShortSupply
import Q5Bounds.Q5.Lower.Frontend.CodeHeadEquality

/-! # Extensionality from agreement along a checked domain

The two sequences may use different pair names and different names
for the values in individual rows. Decode each member by no-strays,
use totality for the other sequence, and compare the two ordered pairs
at a common refinement. -/
set_option pp.maxSteps 2000
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename three two)
open Force (Pf Site pad get ap carry comp checkAt edge carryEdge carryValid)
open DC.First
open GraphKit (depth)
open HeadForcing
open HeadForcing.Dependent (History Link openEx openBoth)
open HeadForcing.Dependent.Transition
open Atoms.EqLogic (eqAt memAt carryEq)
open Q5Bounds.Theory (ordinalFormula)
open Q5Bounds.Choice (seqFormula)
open Decide (carryCheck)
open Foundation (carryMem)
open Order.Compose (Hit Goal done small)

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m}
  {q p r s t x y z a b i j u v Y B F S σ T η : Fin n}

namespace Coordinates
open private Normal.Pair.extract from Q5Bounds.Q5.Lower.Frontend.CodeHeadBoundsPairSame
open private lower from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankDown
open Decide (notMem carryNotMem denyMem)
open Atoms.EqLogic (included carryActive)
variable {c l h J : Fin n}
local notation "op" => VonNeumannArithmetic.ordered
local notation "B₀" => (2^248+2^246+2^239)

private theorem carryPair (k : Force.extend f Γ Δ) (p₁ : Pf Γ (pairAt w p i x z) d) :
    Pf Δ (pairAt (w.map f) (f p) (f i) (f x) (f z)) d := by
  have g := carry k p₁
  rw [Short.Inject.pairRename] at g
  exact g

private theorem pairSize (w : Site n) (p i x z : Fin n) :
    depth (pairAt w p i x z) ≤ 256 :=
  (Source.Forcing.Realize.Critical.forceDepth (op (0:Fin 3) 1 2)
    p w.carrier w.order (three i x z)).trans (by decide +kernel)

attribute [local irreducible] Q5Bounds.Choice.SetForcing.Atomic.translate

/-- A literal representative of the outer pair is not required. -/
private theorem pairByRows (C : Short.Rules Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (left : Pf Γ (pairAt w p i x z) d) (same : Pf Γ (eqAt w p x y) e)
    (one : Pf Γ (doubleAt w p i i s) (2^248))
    (both : Pf Γ (doubleAt w p i y t) (2^248))
    (outer : Pf Γ (doubleAt w p s t c) (2^248)) :
    Pf Γ (eqAt w p z c) (max (max d e) (2^248)+290) := by
  let Δ := pairAt w p i x z :: eqAt w p x y :: eqAt w p i i :: Γ
  have inc : ∀ a ∈ Γ, a ∈ Δ := fun _ h => .tail _ (.tail _ (.tail _ h))
  have j : Force.extend id Γ Δ := Atoms.EqLogic.keep inc
  have g := Normal.pairSame (w:=w) (u:=i) (v:=x) (z:=z)
    (C.A.map j) (C.O.map j) (vp.weaken inc)
    (get (.tail _ (.tail _ List.mem_cons_self))) (get (.tail _ List.mem_cons_self))
    (get List.mem_cons_self) (one.weaken inc) (both.weaken inc) (outer.weaken inc)
  have self := ap (C.A.here.refl p i) vp
  apply (((g.impI.impI.impI.mp self).mp same).mp left).enlarge _ (by unfold Force.T; omega)
  have d₁ := pairSize w p i x z
  have d₂ := Atoms.EqLogic.eqDepth w p x y
  have d₃ := Atoms.EqLogic.eqDepth w p i i
  have d₄ := Atoms.EqLogic.eqDepth w p z c
  simp only [price,depth,Force.K]
  omega

theorem lowerPair (C : Short.Rules Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (vr : Pf Γ (Force.valid w r) 512) (rp : Pf Γ (edge w r p) (2^240))
    (left : Pf Γ (pairAt w p i x z) 0) :
    Pf Γ (pairAt w r i x z) (2^242) := by
  let E := edge w r p
  have O : Force.Preorder (E :: Γ) w := C.O.map (Force.addContext Γ E)
  have g := pairBelow O (Order.extra E vp) (Order.extra E vr)
    (get List.mem_cons_self) (Order.extra E left)
  exact pad (g.inlineProof rp) (by decide)

private theorem fromActive (C : Short.Rules Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (left : Pf Γ (pairAt w p i x z) (2^243)) (same : Pf Γ (eqAt w p x y) (B₀+4))
    (right : Pf Γ (pairAt w p i y c) (2^246)) (obs : Pf Γ (Atoms.EqLogic.active w p c t) 512)
    (no : Pf Γ (notMem w q z t) 512) (pq : Pf Γ (edge w p q) (2^241))
    (vq : Pf Γ (Force.valid w q) 512) : Pf Γ .bot (B₀+1500) := by
  let P := pairAt w p i y c
  have a := Force.addContext Γ P
  have g : Pf (P :: Γ) .bot (B₀+1490) := by
    refine pad (Normal.Pair.extract (w:=w) (u:=i) (v:=y) (z:=c) (e:=B₀+1400)
      (C.O.map a) (Order.extra P vp) (get List.mem_cons_self) ?_) (by decide)
    intro m Δ f j r l h vr rp one both outer
    have k := comp a j
    have D := C.map k
    have vp' := carryValid k vp
    have e₁ := D.A.lowerEq vp' vr rp (carryEq k same)
    let E := edge (w.map f) r (f p)
    have O : Force.Preorder (E :: Δ) (w.map f) := D.O.map (Force.addContext Δ E)
    have pair := pairBelow O (Order.extra E vp') (Order.extra E vr)
      (get List.mem_cons_self) (Order.extra E (carryPair k left))
    have e₂ := pairByRows D vr (pair.inlineProof rp) e₁ one both outer
    have live := Force.active_down (x:=f c) (y:=f t) O
      (Order.extra E vp') (Order.extra E vr) (get List.mem_cons_self)
      (Order.extra E (carryActive k obs))
    have seen := Decide.assignChild (z:=f t) D.A vr (pad (live.inlineProof rp) (by decide)) e₂
    have rq := chainJoin D.O (carryValid k vq) vp' vr rp (carryEdge k pq)
    exact pad (denyMem vr rq (carryNotMem k no) seen) (by decide)
  apply (right.cut g).enlarge _ (by decide)
  have := pairSize w p i y c
  simp only [price,depth,Force.K]
  omega

private theorem fromLink (C : Short.Rules Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (left : Pf Γ (pairAt w p i x z) (2^242)) (same : Pf Γ (eqAt w p x y) B₀)
    (right : Pf Γ (Link w p t i y) 0)
    (no : Pf Γ (notMem w q z t) 512) (pq : Pf Γ (edge w p q) (2^240+16))
    (vq : Pf Γ (Force.valid w q) 512) : Pf Γ .bot (B₀+1800) := by
  refine pad (Short.openLink (e:=B₀+1500) C vp right ?_) (by decide)
  intro m Δ f j r c vr rp obs pair
  have D := C.map j
  have vp' := carryValid j vp
  have vq' := carryValid j vq
  have rq := chainJoin D.O vq' vp' vr rp (carryEdge j pq)
  have l := pairBelow D.O vp' vr (pad rp (by decide)) (carryPair j left)
  have e := D.A.lowerEq vp' vr rp (carryEq j same)
  exact fromActive D vr (pad l (by decide)) e pair obs (carryNotMem j no) (pad rq (by decide)) vq'

/-- The common index may be any name forced into the checked domain. -/
def Agrees (Γ : List (HF.Formula n)) (w : Site n) (p J s t : Fin n) (cost : Nat := B₀) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ r i x y, Pf Δ (Force.valid (w.map f) r) 512 → Pf Δ (edge (w.map f) r (f p)) (2^241) →
      Pf Δ (memAt (w.map f) r i (f J)) (2^246) →
      Pf Δ (Link (w.map f) r (f s) i x) (2^246) →
      Pf Δ (Link (w.map f) r (f t) i y) (2^246) →
      Pf Δ (eqAt (w.map f) r x y) cost

theorem Agrees.map (h : Agrees Γ w p J s t d) (k : Force.extend f Γ Δ) :
    Agrees Δ (w.map f) (f p) (f J) (f s) (f t) d := fun j => h (comp k j)

private theorem viaRow (C : Short.Rules Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (vq : Pf Γ (Force.valid w q) 512) (qp : Pf Γ (edge w q p) (2^239))
    (h : Agrees Γ w p J s t)
    (left : Pf Γ (History w q J Y s) (2^245)) (right : Pf Γ (History w q J Y t) (2^245))
    (zs : Pf Γ (memAt w q z s) (2^245)) (no : Pf Γ (notMem w q z t) 512) :
    Pf Γ .bot (B₀+2400) := by
  refine pad (Normal.readHistory (e:=B₀+2100) C.A C.O vq left zs ?_) (by decide)
  intro m Δ f k u i x vu uq inJ _ pair
  have D := C.map k
  have vq' := carryValid k vq
  let P := edge (w.map f) u (f q)
  have O : Force.Preorder (P :: Δ) (w.map f) := D.O.map (Force.addContext Δ P)
  have hist := refineHistory O (Order.extra P vq') (Order.extra P vu)
    (get List.mem_cons_self) (Order.extra P (carryHistory k right))
  refine pad (Short.Origin.obtainValue (e:=B₀+1800) D vu inJ (hist.inlineProof uq) ?_)
    (by decide)
  intro n₁ Θ g j v y vv vu' _ ty
  have all := comp k j
  have R := C.map all
  have vq₂ := carryValid all vq
  have vu₂ := carryValid j vu
  have uq' := carryEdge j uq
  have vq₁ := chainJoin R.O vq₂ vu₂ vv vu' uq'
  have vp₁ := chainJoin R.O (carryValid all vp) vq₂ vv vq₁ (carryEdge all qp)
  have pair'₁ := carryPair (w:=w.map f) (p:=u) (i:=i) (x:=x) (z:=f z) j pair
  have pair' := lowerPair R vu₂ vv vu' pair'₁
  have zi := lower R.A vq₂ vv vq₁ (carryMem all zs)
  have sx := link R.A R.O vv pair' zi
  have inJ' := carryMem j inJ
  have idx := lower R.A vu₂ vv vu' inJ'
  have xy := h all v (g i) (g x) y vv (pad vp₁ (by decide))
    (pad idx (by decide)) (pad sx (by decide)) (pad ty (by decide))
  have bad := carryNotMem all no
  have ty' : Pf Θ (Link (w.map (g ∘ f)) v (g (f t)) (g i) y) 0 := ty
  exact fromLink R vv pair' xy ty' bad (pad vq₁ (by decide)) vq₂

private theorem includedBy (C : Short.Rules Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (h : Agrees Γ w p J s t)
    (left : Pf Γ (History w p J Y s) (2^241)) (right : Pf Γ (History w p J Y t) (2^241)) :
    Pf Γ (included w p s t) (B₀+2514) := by
  apply Normal.includeVia
  intro m Δ f k r z vr rp obs
  refine pad (Decide.regular (d:=B₀+2400) (σ:=two z (f t)) (C.A.map k) vr
    (.mem 0 1) (by decide) ?_) (by decide)
  intro m₁ Ξ g j q vq qr no
  rw [SetArithmetic.two_map] at no
  have all := comp k j
  have D := C.map all
  have v := carryValid all vp
  have u := carryValid j vr
  have qp := chainJoin D.O v u vq qr (carryEdge j rp)
  have l := refineHistory D.O v vq (pad qp (by decide)) (carryHistory all left)
  have a := refineHistory D.O v vq (pad qp (by decide)) (carryHistory all right)
  have live := Force.active_down (x:=g z) (y:=g (f s)) D.O u vq
    (pad qr (by decide)) (carryActive j obs)
  have yes := Decide.childMember (x:=g z) (y:=g (f s)) D.A vq live
  exact viaRow D v vq (pad qp (by decide)) (h.map all) (pad l (by decide))
    (pad a (by decide)) (pad yes (by decide)) no

theorem sameHistory (C : Short.Rules Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (h : Agrees Γ w p J s t (2^248+2^246+2^238))
    (left : Pf Γ (History w p J Y s) (2^241)) (right : Pf Γ (History w p J Y t) (2^241)) :
    Pf Γ (eqAt w p s t) (B₀+2530) := by
  have l : Agrees Γ w p J s t := by
    intro m Δ f k r i x y vr rp hi sx ty
    exact pad (h k r i x y vr rp hi sx ty) (by decide)
  have rev : Agrees Γ w p J t s := by
    intro m Δ f k r i y x vr rp hi ty sx
    have e := h k r i x y vr rp hi sx ty
    let P := eqAt (w.map f) r x y
    have D := (C.map k).map (Force.addContext Δ P)
    have g : Pf (P :: Δ) (eqAt (w.map f) r y x) Force.T :=
      D.A.symmetry (x:=x) (y:=y) (Order.extra P vr) (get List.mem_cons_self)
    apply (e.cut g).enlarge _ (by decide)
    have a := Atoms.EqLogic.eqDepth (w.map f) r x y
    have b := Atoms.EqLogic.eqDepth (w.map f) r y x
    simp only [price,depth,Force.K]
    omega
  have first := includedBy C vp l left right
  have last := includedBy C vp rev right left
  let Δ := included w p t s :: included w p s t :: Γ
  have k : Force.extend id Γ Δ := Atoms.EqLogic.keep (fun _ h => .tail _ (.tail _ h))
  have g : Pf Δ (eqAt w p s t) (2^241+30) := Atoms.EqLogic.merge
    (p:=p) (x:=s) (y:=t) (w:=w) (C.A.map k).expand (carryValid k vp)
      (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  apply ((g.impI.impI.mp first).mp last).enlarge _ (by decide)
  have h := Atoms.EqLogic.inclDepth w p s t
  have k := Atoms.EqLogic.inclDepth w p t s
  have l := Atoms.EqLogic.eqDepth w p s t
  simp only [price,depth,Force.K]
  omega

end Coordinates
end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName
end
