import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureResidueDomain

/-! # Transport along three literal arrows

An old representative x of the selected domain has a literal image y.
The check of the smaller ordinal maps to the chosen check of the larger
one. The last arrow is exactly the one used to choose the seed.
-/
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

open private Collection.Cross.atThree Collection.Cross.atLinks
  from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankCollectionCross

structure Transport (ps : List (HF.Formula 5)) : Prop where
  run : Run
  rooms : ReadyRooms (Funded.inputs ps)
  paid : Collection.Payment (Funded.inputs ps)
  boxes : Boxes (Funded.inputs ps)
  order : OrderUp

/-- The literal edges on the checked names. The middle name belongs to S
because its raw index is below τ, hence below the old regular stage. -/
theorem TraceFrame.checkPair (c : TraceFrame ps Γ α W M L H t ρ j S u)
    (a : Transport ps) :
    ∃ m, Checked.Card.FirstCheck Γ α m ∧ Inside Γ (targetSite α) L m 0 ∧
      Pf Γ (.mem m S) T ∧ Pf Γ (entry (α 5) (ρ 1) m) (21*T) ∧
      Pf Γ (entry (α 5) m (ρ 2)) (21*T) := by
  obtain ⟨m,r,v⟩ := c.middle
  have ms := pad (c.dom.old v) (show 0+0+2^115 ≤ T by decide)
  refine ⟨m,r,v,ms,?_⟩
  obtain ⟨θ,jl,jt,_,_,cm⟩ := r
  have e := c.frame.head.origin
  have k := pad (c.dom.old c.frame.head.left) (show 0+0+2^115 ≤ T by decide)
  exact ⟨Boxes.checkEdge a.boxes e c.dom k jl (pad c.frame.checks.1 (by decide)) (pad cm (by decide)),
    Boxes.checkEdge a.boxes e c.dom ms jt (pad cm (by decide)) (pad c.frame.checks.2 (by decide))⟩

theorem TraceFrame.send {m : Fin n} (c : TraceFrame ps Γ α W M L H t ρ j S u)
    (a : Transport ps) (vp : Pf Γ (Force.valid (targetSite α) p) 512)
    (pin : Pf Γ (edge (targetSite α) p (α 13)) (T+5))
    (nx : Pf Γ (named (targetSite α) x) T)
    (sx : Pf Γ (.mem x S) T) (xy : Pf Γ (entry (α 5) x y) T)
    (dx : Pf Γ (eqAt (targetSite α) p (ρ 4) x) 512)
    (arrow : Pf Γ (entry (α 5) (ρ 1) m) (21*T)) :
    Pf Γ (tr (targetSite α) p (three y m u) (receives 0 1 2)) (300*T) := by
  have e := c.frame.head.origin
  have A := Listing.basis e
  have ns := c.frame.ready.names
  have d := Force.down A.order (by decide +kernel) c.frame.ready.live
    (pad vp (by decide)) pin c.frame.receivesAt
  have r := Collection.relate A vp (ns 4) (ns 1) (ns 2) nx (ns 1)
    (pad dx (by decide)) (pad (Force.ap (A.here.refl p (ρ 1)) vp) (by decide))
  have law := Collection.changeSlots (P:=receives 0 1 2) A vp r (by decide +kernel) d
  have k := pad (c.dom.old c.frame.head.left) (show 0+0+2^115 ≤ T by decide)
  have l := pad (c.dom.old c.frame.head.right) (show 0+0+2^115 ≤ T by decide)
  rw [c.frame.slot] at l
  let P := entry (α 5) (ρ 1) m
  have i := Force.addContext Γ P
  have live := Collection.Cross.atThree (Q:=fun z => Pf (P::Γ) (.mem z S) T)
    (x:=x) (y:=ρ 1) (z:=ρ 2) (pad (Order.extra P sx) (by decide))
    (Order.extra P k) (Order.extra P l)
  have links := Collection.Cross.atLinks (x:=x) (y:=ρ 1) (z:=ρ 2)
    (x':=y) (y':=m) (z':=u) (pad (Order.extra P xy) (by decide))
    (get List.mem_cons_self) (pad (Order.extra P c.link) (by decide))
  have sent := Run.send a.run (σ:=three x (ρ 1) (ρ 2)) (τ:=three y m u)
    (P:=receives 0 1 2) a.rooms a.paid (comp e i) (c.dom.map i)
    (pad (Order.extra P vp) (by decide)) (pad (Order.extra P pin) (by decide))
    live links (by decide +kernel) (downReceives a.order) (by decide)
    (pad (Order.extra P law) (by decide +kernel))
  exact pad (sent.inlineProof arrow) (by decide)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
end
