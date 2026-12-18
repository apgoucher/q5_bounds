import Q5Bounds.Q5.Lower.Frontend.CodeInitialListingGraphRows

/-! # Functionality of the listing in the higher order -/
set_option pp.maxSteps 1800
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName.Enumeration
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename three two)
open Force (Pf K Site pad get ap carry comp checkAt edge carryEdge carryValid)
open DC.First
open GraphKit (depth depth_and depth_ex depth_rename)
open Order.Compose (Hit Goal done)
open HeadForcing
open HeadForcing.Dependent (History Link)
open HeadForcing.Dependent.Transition
open Search.Reflection.Operation.Forward.Joint
open Search.Reflection.Operation.Forward.Joint.Lookup.Listing
open Transversal (assigned assignedMap assignedSize)
open Decide (carryCheck)
open Decide.Graph (carryPair)
open Atoms.EqLogic (active memAt eqAt)
open GroundRules (Ready Rule)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m}
  {S Y F E σ p q r z c a i b u x y j H t v : Fin n}
local notation "op" => VonNeumannArithmetic.ordered

open Power.Recode.Common (Agreement)
open Search.Reflection
open Atoms.EqLogic (carryEq)
open Short.Inject (flipEq)

local notation "J₀" => (2^248+30000)
local notation "J₂" => (2^248+2^247+300000)

attribute [local irreducible] Q5Bounds.Choice.SetForcing.Atomic.translate

/-- A decoded row remembers the condition that originally registered
the assignment. It can therefore be compared with another row later. -/
structure Observed (Γ : List (HF.Formula n)) (w : Site n) (σ E r x y : Fin n)
    (d : Nat) : Prop where
  row : ∃ p a i b u, Mark Γ w σ E p a i b u ∧ Pf Γ (edge w r p) (2^243) ∧
    Pf Γ (eqAt w r i x) d ∧ Pf Γ (eqAt w r b y) d

theorem Table.observe (tab : Table Γ w S σ Y E F) (C : Short.Rules Γ w)
    (vp : Pf Γ (Force.valid w p) 512) (src : Pf Γ (Link w p F x y) (2^241))
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ r, Pf Δ (Force.valid (w.map f) r) 512 →
        Pf Δ (edge (w.map f) r (f p)) (2^239) →
        Observed Δ (w.map f) (f σ) (f E) r (f x) (f y) J₀ → Pf Δ .bot d) :
    Pf Γ .bot (max d (2^247)+2500) := by
  refine pad (Short.openLink (e:=max d (2^247)+2200) C vp src ?_) (by omega)
  intro m Δ f k v z vv vp' act pair
  refine pad ((tab.map k).inspect (d:=max d (2^247)+750) (C.map k) vv act ?_) (by omega)
  intro l Ξ g j s a i b u h vs o
  have kj := comp k j
  have obs := carry j pair
  rw [Short.Inject.pairRename] at obs
  have vv₁ := carryValid j vv
  refine pad (Short.Inject.inject (e:=d) (C.A.map kj) (C.O.map kj) vv₁ o obs ?_) (by omega)
  intro m' Θ v' e r vr rv eqI eqB
  have all := comp kj e
  have M := h.map e
  have O := C.O.map all
  have vv₂ := carryValid e vv₁
  have rs := chainJoin O M.valid vv₂ vr rv (carryEdge e vs)
  have rp := chainJoin O (carryValid all vp) vv₂ vr rv (carryEdge (comp j e) vp')
  exact go all r vr (pad rp (by decide)) ⟨_,_,_,_,_,M,pad rs (by decide),eqI,eqB⟩

private theorem paired (C : Short.Rules Γ w) (agree : Agreement Γ w σ)
    (same : Pf Γ (Same.allChecks w) (2^246+31)) (fn : Pf Γ (functional E) 0)
    (vq : Pf Γ (Force.valid w q) 512) (vr : Pf Γ (Force.valid w r) 512)
    (rq : Pf Γ (edge w r q) (2^239))
    (one : Observed Γ w σ E q x y J₀) (two : Observed Γ w σ E r x z J₀) :
    Pf Γ (eqAt w r y z) J₂ := by
  obtain ⟨p,a,i,b,u,M,qp,ix,by'⟩ := one.row
  obtain ⟨p',a',i',b',u',N,rp,jx,bz⟩ := two.row
  have ra := chainJoin C.O M.valid vq vr rq qp
  have ix' := C.A.lowerEq vq vr rq ix
  have by₁ := C.A.lowerEq vq vr rq by'
  have mid := ap (ap (ap (C.A.here.trans r i x i') vr) ix') (flipEq C.A vr jx)
  have eql := Same.toGround same (pad vr (by decide))
    (pad M.check (by decide)) (pad N.check (by decide))
  have aa := ap eql mid
  have k := Force.addContext Γ (.eq a a')
  have one' := M.map k
  have two' := N.map k
  have agree' : Agreement (.eq a a' :: Γ) w σ := Agreement.map agree k
  have close := matching (C.map k) agree' (Order.extra _ fn) one' two' (carryValid k vr)
    (pad (carryEdge k ra) (by decide)) (pad (carryEdge k rp) (by decide)) (get List.mem_cons_self)
  have join := close.inlineProof aa
  have yb := flipEq C.A vr by₁
  have yb' := ap (ap (ap (C.A.here.trans r y b b') vr) yb) join
  exact pad (ap (ap (ap (C.A.here.trans r y b' z) vr) yb') bz) (by decide)

theorem Observed.map (h : Observed Γ w σ E q x y d) (k : Force.extend f Γ Δ) :
    Observed Δ (w.map f) (f σ) (f E) (f q) (f x) (f y) d := by
  obtain ⟨p,a,i,b,u,M,pr,v,t⟩ := h.row
  exact ⟨f p,f a,f i,f b,f u,M.map k,carryEdge k pr,carryEq k v,carryEq k t⟩

def sameRule : Rule :=
  Rule.induct Same.predicate (by decide) (Same.predDepth.trans (by decide))

private theorem moveFn (i : Force.extend f Γ Δ) (h : Pf Γ (functional E) 0) :
    Pf Δ (functional (f E)) 0 := carry i h

private theorem singleAt (tab : Table Γ w S σ Y E F) (C : Short.Rules Γ w)
    (same : Pf Γ (Same.allChecks w) (2^246+31)) (agree : Agreement Γ w σ)
    (fn : Pf Γ (functional E) 0) (q : Fin n) : Single Γ w q F (2^249-1000) := by
  intro m Δ f k p i x y vp _ left right
  refine pad (Decide.regular (σ:=two x y) (d:=J₂+8100) (C.A.map k) vp (.eq 0 1)
    (by decide) ?_) (by decide)
  intro n₁ Γ₁ f₁ j₁ v vv low deny
  rw [SetArithmetic.two_map] at deny
  have k₁ := comp k j₁
  have L := C.map k₁
  have vp₁ := carryValid j₁ vp
  have l := Short.belowLink L.O vp₁ vv (pad low (by decide)) (Short.carryLink j₁ left)
  have r := Short.belowLink L.O vp₁ vv (pad low (by decide)) (Short.carryLink j₁ right)
  refine pad ((tab.map k₁).observe (d:=J₂+4500) L vv (pad l (by decide)) ?_) (by decide)
  intro n₂ Γ₂ f₂ j₂ s vs sv o₁
  have k₂ := comp k₁ j₂
  have M := C.map k₂
  have vv₂ := carryValid j₂ vv
  have r₂ := Short.belowLink M.O vv₂ vs sv (Short.carryLink j₂ r)
  refine pad ((tab.map k₂).observe (d:=J₂+200) M vs (pad r₂ (by decide)) ?_) (by decide)
  intro n₃ Γ₃ f₃ j₃ t vt ts o₂
  have all := comp k₂ j₃
  have back := comp j₂ j₃
  have vs' := carryValid j₃ vs
  have vv₃ := carryValid j₃ vv₂
  have tv := chainJoin (C.O.map all) vv₃ vs' vt ts (carryEdge j₃ sv)
  have fn' := moveFn all fn
  have e := paired (C.map all) (Agreement.map agree all) (Short.sameMap all same)
    fn' vs' vt ts (o₁.map j₃) o₂
  have no := Decide.carryNotEq (w:=((w.map f).map f₁)) (p:=v) (x:=f₁ x) (y:=f₁ y) back deny
  exact pad (Decide.denyEq vt tv no e) (by decide)

theorem Table.single (tab : Table Γ w S σ Y E F) (C : Short.Rules Γ w)
    (h : Ready Γ PathName.rules) (paid : Ready Γ [sameRule]) (agree : Agreement Γ w σ)
    (fn : Pf Γ (functional E) 0) (vq : Pf Γ (Force.valid w q) 512) :
    Pf Γ (tr q w.carrier w.order (three F S Y) (functional 0)) (2^249) := by
  have same := Same.runOf (w:=w) ⟨C.E,C.A,Decide.realise _ C.E C.pair C.zero C.uniq⟩
    (h extRule (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (paid sameRule (.head _))
  exact pad (Single.force (singleAt tab C same agree fn q) C.O vq S Y) (by decide)

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName.Enumeration
end
