import Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryExtensional

/-! # Equality for histories with distinct ranges

Only the common checked domain is used when locating the matching
row in the other history. The equality of the row values can have a
larger derivation than the pair comparison itself. Discharge it by a
cut so that the price of the comparison is governed by their maximum. -/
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
open private carryPair fromLink from Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryExtensional
open private lower from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankDown
open Decide (notMem carryNotMem denyMem)
open Atoms.EqLogic (included carryActive)
variable {c l h J : Fin n}
variable {X : Fin n}
local notation "B₁" => (2^249+2^247+128)

attribute [local irreducible] Q5Bounds.Choice.SetForcing.Atomic.translate

private theorem throughOther (C : Short.Rules Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (vq : Pf Γ (Force.valid w q) 512) (qp : Pf Γ (edge w q p) (2^239))
    (h : Agrees Γ w p J s t B₁)
    (left : Pf Γ (History w q J X s) (2^245)) (right : Pf Γ (History w q J Y t) (2^245))
    (zs : Pf Γ (memAt w q z s) (2^245)) (no : Pf Γ (notMem w q z t) 512) :
    Pf Γ .bot (B₁+2400) := by
  refine pad (Normal.readHistory (e:=B₁+2100) C.A C.O vq left zs ?_) (by decide)
  intro m Δ f k u i x vu uq inJ _ pair
  have D := C.map k
  have vq' := carryValid k vq
  let P := edge (w.map f) u (f q)
  have O : Force.Preorder (P :: Δ) (w.map f) := D.O.map (Force.addContext Δ P)
  have hist := refineHistory O (Order.extra P vq') (Order.extra P vu)
    (get List.mem_cons_self) (Order.extra P (carryHistory k right))
  refine pad (Short.Origin.obtainValue (e:=B₁+1800) D vu inJ (hist.inlineProof uq) ?_)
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
  let P := eqAt (w.map (g ∘ f)) v (g x) y
  have iP := Force.addContext Θ P
  have contradiction := fromLink (t:=g (f t)) (i:=g i) (x:=g x) (y:=y) (z:=g (f z))
    (R.map iP) (Order.extra P vv) (Order.extra P pair') (get List.mem_cons_self)
    (Order.extra P ty') (Order.extra P bad) (pad (Order.extra P vq₁) (by decide))
    (Order.extra P vq₂)
  apply (xy.cut contradiction).enlarge _ (by decide)
  have bound := Atoms.EqLogic.eqDepth (w.map (g ∘ f)) v (g x) y
  simp only [price,depth,Force.K]
  omega

private theorem includeAcross (C : Short.Rules Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (h : Agrees Γ w p J s t B₁)
    (left : Pf Γ (History w p J X s) (2^241)) (right : Pf Γ (History w p J Y t) (2^241)) :
    Pf Γ (included w p s t) (B₁+2514) := by
  apply Normal.includeVia
  intro m Δ f k r z vr rp obs
  refine pad (Decide.regular (d:=B₁+2400) (σ:=two z (f t)) (C.A.map k) vr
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
  exact throughOther D v vq (pad qp (by decide)) (h.map all) (pad l (by decide))
    (pad a (by decide)) (pad yes (by decide)) no

theorem sameHistory' (C : Short.Rules Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (h : Agrees Γ w p J s t (2^249+2^247))
    (left : Pf Γ (History w p J X s) (2^241)) (right : Pf Γ (History w p J Y t) (2^241)) :
    Pf Γ (eqAt w p s t) (2^249+2^247+2^241) := by
  have l : Agrees Γ w p J s t B₁ := by
    intro m Δ f k r i x y vr rp hi sx ty
    exact pad (h k r i x y vr rp hi sx ty) (by decide)
  have rev : Agrees Γ w p J t s B₁ := by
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
  have first := includeAcross C vp l left right
  have last := includeAcross C vp rev right left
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
