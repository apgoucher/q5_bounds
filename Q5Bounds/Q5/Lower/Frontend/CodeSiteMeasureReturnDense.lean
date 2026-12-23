import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureResidueFinish

/-! Choose representatives in the critical universe by density. Lower the first equality along the second refinement, and transport the two argument slots at once. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open GraphKit (depth)
open Measure.Pinned (targetSite validAt)
open Prepared.Bearing.HeadSite (expanded)
open Force (Pf T get pad comp carry checkAt named tr Bundle)
open private Listing.basis from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankDown
open private Force.trRename from Q5Bounds.Q5.Lower.Frontend.CodeSetForceProof

variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {ps : List (HF.Formula 5)} {f : Fin n → Fin m} {α : Fin 19 → Fin n}
  {B W M L H k z J s j : Fin n} {t : Fin 6 → Fin n} {ρ : Fin 7 → Fin n}

attribute [local irreducible] Force.tr Force.checkAt

open Superhuge (subset both)
open Two (domain orderType)
open Force (edge carryValid carryEdge carryTr)
open Atoms.EqLogic (memAt eqAt active carryEq carryActive)
open Collection.Cross (Run ReadyRooms Boxes Up Down)
variable {x y p q S u : Fin n}

attribute [local irreducible] memAt eqAt

open Collection.Cross (upEx upAnd upMem)
open private Collection.Cross.atThree Collection.Cross.atLinks
  from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankCollectionCross

namespace Back
variable {D : HF.Formula 3} {r a b : Fin n}
open private Union.botAt from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankUnionIntro
open Collection (changeSlots advance relate nextEdge)
open Foundation (carryMem)

def Raw (ps : List (HF.Formula 5)) (P : HF.Formula 3) : Prop :=
  ∀ {n} {Γ : List (HF.Formula n)} {α : Fin 19 → Fin n} {W M L H t ρ j S u},
    TraceFrame ps Γ α W M L H t ρ j S u →
    ∀ {x y p}, Pf Γ (Force.valid (targetSite α) p) 512 →
    Pf Γ (edge (targetSite α) p (α 13)) (4*T) →
    Inside Γ (targetSite α) (α 12) x (57+2^120) →
    Inside Γ (targetSite α) (α 12) y (57+2^120) →
    Pf Γ (tr (targetSite α) p (three x y (ρ 2)) P) (80*T) →
    Pf Γ (tr (targetSite α) p (three x y (ρ 1)) P) (300*T)

theorem throughMembers (c : TraceFrame ps Γ α W M L H t ρ j S u) (small : depth D ≤ 99)
    (jump : Raw ps D)
    (vr : Pf Γ (Force.valid (targetSite α) r) 512)
    (rp : Pf Γ (edge (targetSite α) r (α 13)) (2*T))
    (ny : Pf Γ (named (targetSite α) y) 512) (nz : Pf Γ (named (targetSite α) z) 512)
    (hy : Pf Γ (memAt (targetSite α) r y (ρ 0)) (50*T))
    (hz : Pf Γ (memAt (targetSite α) r z (ρ 0)) (50*T))
    (rel : Pf Γ (tr (targetSite α) r (three y z (ρ 2)) D) 512) :
    Pf Γ (tr (targetSite α) r (three y z (ρ 1)) D) (302*T) := by
  let A := Listing.basis c.frame.head.origin
  have u := c.frame.head.un
  have vp := c.frame.ready.live
  have nr := c.frame.ready.names 2
  have nj := c.frame.ready.names 1
  have cap := small.trans (by decide : 99 ≤ 100)
  refine pad (Decide.smallStable A.order vr (small.trans (by decide))
    (Decide.belowI (d:=301*T) (by simp only [depth,Force.B]; omega) ?_)) (by decide)
  intro m Δ f i q vq qr no
  rw [Union.botAt]
  rw [SetArithmetic.three_map] at no
  refine pad (Foundation.witness (k:=301*T-160) (carryMem i hy) vq qr ?_) (by decide)
  intro k Ξ g j s a vs sq act ya
  have ij := comp i j
  have state := A.map ij
  have old := (u.map ij).read act
  have vqj := carryValid j vq
  have linkj := carryEdge j qr
  have sr := Force.join state.order (pad (carryValid ij vr) (by decide))
    (pad vqj (by decide)) (pad vs (by decide))
    (pad sq (by decide)) (pad linkj (by decide))
  refine pad (Foundation.witness (k:=301*T-320) (carryMem ij hz)
    (pad vs (by decide)) sr ?_) (by decide)
  intro l Θ h o t b vt ts child zb
  have io := comp ij o
  have C := A.map io
  have vs' := carryValid o vs
  have sq' := carryEdge o sq
  have vq' := carryValid (comp j o) vq
  have old' := old.map o
  have sm := (u.map io).read child
  have ya' := carryEq o ya
  have hya := C.lowerEq vs' vt ts ya'
  have names {v : Fin n} (nv : Pf Γ (named (targetSite α) v) T) :=
    relate C vt (pad (carry io ny) (by decide)) (pad (carry io nz) (by decide))
      (carry io nv) (pad old'.live (by decide)) (pad sm.live (by decide))
      (pad hya (by decide)) (pad zb (by decide))
  have part := carryTr ij rel
  rw [SetArithmetic.three_map] at part
  have step := Force.down state.order (small.trans (by decide)) (pad (carryValid ij vr) (by decide))
    (pad vs (by decide)) sr part
  have step' := carryTr o step
  rw [SetArithmetic.three_map] at step'
  have now := Collection.advance C vs' vt ts step' cap
  have arg := changeSlots C vt (names nr) cap now
  have link := Foundation.chain state (pad (carryValid ij vp) (by decide))
    (pad (carryValid ij vr) (by decide)) (pad vs (by decide)) sr (carryEdge ij rp)
  have link' := carryEdge o link
  have tp := nextEdge C vs' vt (pad (carryValid io vp) (by decide)) ts
    link'
  have ans := jump (c.map io) vt (pad tp (by decide)) old' sm (pad arg (by unfold T;omega))
  have out := changeSlots C vt (names nj).flip cap ans
  have tq := nextEdge C vs' vt (pad vq' (by decide))
    ts sq'
  have neg := carryTr (comp j o) no
  rw [SetArithmetic.three_map] at neg
  exact pad (Decide.contradict (small.trans (by decide)) vt tq neg out) (by decide)

end Back
end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
end
