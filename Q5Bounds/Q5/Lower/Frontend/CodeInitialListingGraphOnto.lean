import Q5Bounds.Q5.Lower.Frontend.CodeInitialListingGraphEmit
import Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryRoster

/-! # The listing covers the upper name

Read an active representative, expose its ground origin, and add a row
for that origin. The new coordinate and its check are chosen only at
the refined condition. Equality of names then gives the required row
for the member originally requested. -/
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

open GraphKit.Orders (inLevelF coordinateF)
open Atoms.EqLogic (carryActive carryEq)
open private lower from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankDown
variable {M L : Fin n}

local notation "B₁" => (2^248+2^246)
local notation "B₂" => (2^248+2^247)

private theorem bringCoord (j : Force.extend f Γ Δ) (c : Pf Γ (coordinateF σ) 0) :
    Pf Δ (coordinateF (f σ)) 0 := by
  have a := carry j c
  rw [Order.Compose.renCoord] at a
  exact a

private theorem bringEntry (j : Force.extend f Γ Δ) (c : Pf Γ (entry E u b) d) :
    Pf Δ (entry (f E) (f u) (f b)) d := carry j c

private theorem extract {ρ : Fin 4 → Fin n}
    (h : Pf Γ (tr p w.carrier w.order ρ (.mem 0 3)) 0) :
    Pf Γ (memAt w p (ρ 0) (ρ 3)) 0 := h

attribute [local irreducible] Q5Bounds.Choice.SetForcing.Atomic.translate

private theorem insertAt (tab : Table Γ w S σ Y E F) (C : Short.Rules Γ w)
    (Z : Coverage.Region Γ w L M) (co : Pf Γ (coordinateF σ) 0)
    (lt : Pf Γ (.mem σ L) 0) (ck : Pf Γ (checkAt S σ) 512)
    (vp : Pf Γ (Force.valid w p) 512)
    (act : Pf Γ (Atoms.EqLogic.active w p b Y) 512) (eq : Pf Γ (eqAt w p x b) 512)
    (row : Pf Γ (entry E u b) (2^246)) (level : Pf Γ (inLevelF u σ) (2^200))
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ r, Pf Δ (Force.valid (w.map f) r) 512 → Pf Δ (edge (w.map f) r (f p)) 512 →
        Pf Δ (covered (w.map f) r (f F) (f S) (f Y) (f x)) B₁ → Pf Δ .bot (B₁+50)) :
    Pf Γ .bot (B₁+2^242) := by
  refine pad (Z.insert (d:=B₁+200) vp co lt level C.zero ?_) (by decide)
  intro m Δ f k r a aσ _ vr rp assigned
  refine pad (HeadForcing.withCheck (Q:=.bot) (d:=B₁+50) (C.checks.map k) a
    (of_decide_eq_true rfl) ?_) (by decide)
  intro l Ξ g j i check
  have all := comp k j
  have D := C.map all
  have prev := carryValid all vp
  have live := carryValid j vr
  have le := carryEdge j rp
  have act' := Force.active_down (x:=g (f b)) (y:=g (f Y)) D.O prev live (pad le (by decide)) (carryActive all act)
  have eq' := D.A.lowerEq prev live le (carryEq all eq)
  have row' := carry j assigned
  rw [assignedMap] at row'
  exact go all _ live le ((tab.map all).emitAt D live (bringEntry all row)
    (carryCheck all ck) (pad (carry j aσ) (by decide)) (pad check (by decide)) act'
    row' (pad eq' (by decide)))

private theorem atMember (tab : Table Γ w S σ Y E F) (C : Short.Rules Γ w)
    (Z : Coverage.Region Γ w L M) (co : Pf Γ (coordinateF σ) 0)
    (lt : Pf Γ (.mem σ L) 0) (ck : Pf Γ (checkAt S σ) 512)
    (vp : Pf Γ (Force.valid w p) 512) (mem : Pf Γ (memAt w p x Y) 0)
    (src : Origin Γ w Y E σ) : Pf Γ (covered w p F S Y x) (B₂+1000) := by
  let ρ : Fin 4 → Fin n := Fin.cases x (three F S Y)
  refine pad (regularEx (p:=p) (P:=indexF) (σ:=ρ) (d:=B₁) (e:=B₂)
    C.O (by decide +kernel) ?_) (by decide)
  intro m Δ f j v vv vp' take
  have low := lower (C.A.map j) (carryValid j vp) vv vp' (Foundation.carryMem j mem)
  have refl := ap ((C.O.map j).refl v) vv
  refine pad (Foundation.witness (k:=B₁+2^245) low (pad vv (by decide : _ ≤ 2^239))
    (pad refl (by decide)) ?_) (by decide)
  intro l Ξ g k r b vr rv act eq
  have jk := comp j k
  refine pad (src jk r b vr act (d:=B₁+2^242) ?_) (by decide)
  intro t Θ h u a row level
  have all := comp jk u
  have vr' := carryValid u vr
  have act' := carryActive u act
  have eq' := carryEq u eq
  refine insertAt (tab.map all) (C.map all) (Z.map all) (bringCoord all co)
    (carry all lt) (carryCheck all ck) vr' act' eq' row level ?_
  intro l₁ Ω h₁ e s vs sr yes
  have back := comp (comp k u) e
  have vv₁ := carryValid back vv
  have vr₁ := carryValid e vr'
  have sv := chainJoin (C.O.map (comp all e)) vv₁
    vr₁ vs sr (carryEdge (comp u e) rv)
  refine pad (take back s vs (pad sv (by decide)) ?_) (by decide)
  unfold ρ
  rw [vectorMap]
  exact yes

theorem Table.onto (tab : Table Γ w S σ Y E F) (C : Short.Rules Γ w)
    (Z : Coverage.Region Γ w L M) (co : Pf Γ (coordinateF σ) 0)
    (lt : Pf Γ (.mem σ L) 0) (ck : Pf Γ (checkAt S σ) 512)
    (_vq : Pf Γ (Force.valid w q) 512) (src : Origin Γ w Y E σ) :
    Pf Γ (tr q w.carrier w.order (three F S Y) Coverage.onto) (2^249) := by
  refine pad (introEvery (p:=q) (σ:=three F S Y) (C:=w.carrier) (D:=w.order) (φ:=.imp (.mem 0 3) (ex indexF)) (d:=B₂+1010) (by decide +kernel) ?_)
    (by decide)
  intro m Δ f j x
  rw [SetArithmetic.three_map]
  let ρ : Fin 4 → Fin m := Fin.cases x (three (f F) (f S) (f Y))
  refine introAt (σ:=ρ) (a:=.mem 0 3) (b:=ex indexF) (d:=B₂+1000) (f q)
    (by decide +kernel) ?_
  intro b Θ g k v vv _ h
  have a := comp j k
  have mem := extract (w:=w.map (g ∘ f)) (ρ:=g ∘ ρ) h
  unfold ρ
  rw [vectorMap]
  exact atMember (x:=g x) (tab.map a) (C.map a) (Z.map a) (bringCoord a co)
    (carry a lt) (carryCheck a ck) (pad vv (by decide)) mem (fun l => src (comp a l))

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName.Enumeration
end
