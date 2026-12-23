import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureReturnAction
import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureReturnBase

/-! One old-name argument for both backward existential tests. -/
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
open private Line.rename_and Line.rename_ex from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private Listing.atomicAt from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankTrans
open private Listing.lower from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankDown
open Measure (firstRow nextRow big atBig)
open Force (Site)
open Collection (nextEdge)

private theorem atFirst {w : Site n} {l} (σ : Fin (l+1) → Fin n) (i : Fin (l+1)) :
    tr w p σ (ex (firstRow 0 i)) = tr w p (three (σ 0) (σ 0) (σ i)) (ask false) := by
  have eq : ex (firstRow 0 i) = rename (three 0 0 i) (ask false) := by
    change ex (firstRow 0 i) = rename (three 0 0 i) (ex (firstRow 0 2))
    simp only [Line.rename_and,Line.rename_ex,firstRow,rename,atBig]
    rfl
  rw [eq,Force.trRename,SetArithmetic.three_map]

private theorem atNext {w : Site n} {l} (σ : Fin (l+2) → Fin n) (i : Fin (l+2)) :
    tr w p σ (ex (nextRow 1 0 i)) = tr w p (three (σ 1) (σ 0) (σ i)) (ask true) := by
  have eq : ex (nextRow 1 0 i) = rename (three 1 0 i) (ask true) := by
    change ex (nextRow 1 0 i) = rename (three 1 0 i) (ex (nextRow 0 1 2))
    simp only [Line.rename_and,Line.rename_ex,nextRow,rename,atBig]
    rfl
  rw [eq,Force.trRename,SetArithmetic.three_map]

private theorem member (c : TraceFrame ps Γ α W M L H t ρ j S u)
    (vp : Pf Γ (Force.valid (targetSite α) p) 512)
    (m : Pf Γ (memAt (targetSite α) p x (ρ 1)) 512) :
    Pf Γ (memAt (targetSite α) p x (ρ 0)) (20*T) :=
  Checked.Card.smallMember c.frame.head.origin c.frame.head.un
    (pad c.frame.checks.1 (by decide)) (pad c.frame.head.left.live (by decide)) vp m

theorem first (run : Upper.AtHead (Funded.inputs ps)) (a : Transport ps)
    (big : Pass) : Required ps (Measure.first 1 2) := by
  intro n Γ α W M L H t ρ j S u c
  unfold Measure.first
  refine pad (Decide.forallI (d:=302*T+20) (by decide +kernel) ?_) (by decide)
  intro m Δ f i x nx
  refine Decide.belowI (d:=302*T+10) (by decide +kernel) ?_
  intro l Ξ g h p vp pin mem
  rw [Listing.atomicAt] at mem
  have d := c.map (comp i h)
  have src := member (x:=g x) d vp mem
  refine Decide.belowI (d:=302*T) (by decide +kernel) ?_
  intro k Φ b j q vq qp yes
  rw [atFirst] at yes ⊢
  have last := d.map j
  have A := Listing.basis last.frame.head.origin
  have pv := carryValid j vp
  have qq := nextEdge A pv vq last.frame.ready.live qp (carryEdge j pin)
  have arg := Listing.lower A pv vq qp (Foundation.carryMem j src)
  have live := carry (comp h j) nx
  exact throughMembers (y:=b (g x)) (z:=b (g x)) last (small false)
    (literal run a (small false) (pass big false)) vq (pad qq (by decide))
    live live (pad arg (by decide)) (pad arg (by decide)) yes

theorem next (run : Upper.AtHead (Funded.inputs ps)) (a : Transport ps)
    (big : Pass) : Required ps (Measure.next 1 2) := by
  intro n Γ α W M L H t ρ j S u c
  unfold Measure.next
  refine pad (Decide.forallI (d:=302*T+36) (by decide +kernel) ?_) (by decide)
  intro m Δ f i x nx
  refine Decide.belowI (d:=302*T+26) (by decide +kernel) ?_
  intro l Ξ g h p vp pin mem
  rw [Listing.atomicAt] at mem
  have d := c.map (comp i h)
  have src := member (x:=g x) d vp mem
  refine Decide.forallI (d:=302*T+20) (by decide +kernel) ?_
  intro k Φ b j y ny
  refine Decide.belowI (d:=302*T+10) (by decide +kernel) ?_
  intro k₁ Φ₁ a₁ i₁ r vr rp hy
  rw [Listing.atomicAt] at hy
  have jj := comp j i₁
  have mid := d.map jj
  have A := Listing.basis mid.frame.head.origin
  have pv := carryValid jj vp
  have qq := nextEdge A pv vr mid.frame.ready.live rp (carryEdge jj pin)
  have arg := Listing.lower A pv vr rp (Foundation.carryMem jj src)
  have snd := member (x:=a₁ y) mid vr hy
  refine Decide.belowI (d:=302*T) (by decide +kernel) ?_
  intro k₂ Φ₂ a₂ i₂ q vq qr yes
  rw [atNext] at yes ⊢
  have last := mid.map i₂
  have B := Listing.basis last.frame.head.origin
  have rv := carryValid i₂ vr
  have tp := nextEdge B rv vq last.frame.ready.live qr (carryEdge i₂ qq)
  have xx := Listing.lower B rv vq qr (Foundation.carryMem i₂ arg)
  have yy := Listing.lower B rv vq qr (Foundation.carryMem i₂ snd)
  exact throughMembers (y:=a₂ (a₁ (b (g x)))) (z:=a₂ (a₁ y)) last (small true)
    (literal run a (small true) (pass big true)) vq (pad tp (by decide))
    (carry (comp (comp h jj) i₂) nx) (carry (comp i₁ i₂) ny)
    (pad xx (by decide)) (pad yy (by decide)) yes

end Back
end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
end
