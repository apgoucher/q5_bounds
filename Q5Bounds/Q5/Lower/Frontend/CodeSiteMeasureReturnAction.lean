import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureReturnLogic
import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureReturnDense

/-! Signed backward transfer at two arbitrary literal names of rank below the critical ordinal. -/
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

open Superhuge (subset domain orderType both)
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
open Order.Compose.Joint.Ordinals (backwardOfImages)
open Collection (Domain Payment)
open Collection.Cross (High Names oldHead paidCollection)
open Measure.Pinned (sourceSite)
open private Collection.Cross.runAt from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankCollectionCross
variable {Ω : List (HF.Formula 1)} {P : HF.Formula 3} {σ τ : Fin 3 → Fin n}

theorem takeBack (top : High Γ α S) (run : Run) (rooms : ReadyRooms Ω) (paid : Payment Ω)
    (e : Force.extend α (expanded (target (site Ω))) Γ) (g : Domain Γ α W M L S)
    (v : Pf Γ (Force.valid (targetSite α) p) T)
    (l : Pf Γ (edge (targetSite α) p (α 13)) (4*T))
    (live : Names Γ S σ) (link : ∀ i, Pf Γ (entry (α 5) (σ i) (τ i)) T)
    (sa : depth P ≤ 99) (up : High.Up P d) (cost : d ≤ 240*T)
    (yes : Pf Γ (tr (targetSite α) p τ P) (80*T)) :
    Pf Γ (tr (targetSite α) p σ P) (270*T) := by
  let Q := Force.valid (targetSite α) p
  have j := Force.addContext Γ Q
  refine pad (Deriv.inlineProof (d:=243*T+7*T) ?_ v) (by decide)
  have e₀ := comp e j
  refine Collection.Cross.runAt (B:=P) (τ:=σ) (p:=p) (d:=243*T) e₀ paid (g.map j) (get List.mem_cons_self)
    (Order.extra Q l) (sa.trans (by decide)) ?_
  intro m Δ f i D c desc q pin
  have z := comp j i
  have e' := comp e z
  have g' := g.map z
  have t : Names Δ (f S) (f ∘ σ) := live.map z
  have s : High.State Δ ((f ∘ id) ∘ α) D (f S) :=
    ⟨⟨⟨Ω,f W,f M,f L,paid,e',g'⟩,desc,⟨f (σ 0),t 0⟩⟩,by
      obtain ⟨ps,W',M',L',H',e₁,hi,run',dg⟩ := top
      exact ⟨ps,f W',f M',f L',f H',comp e₁ z,Upper.move hi z,run',dg.map z⟩⟩
  have sm : depth (Force.N P) ≤ 100 := by simp only [depth];omega
  have sets := run.readAt (σ:=f ∘ σ) (τ:=f ∘ τ) rooms e' g' desc sm
    t (fun k => carry z (link k))
  have old := backwardOfImages (a:=P) (R:=D) (S:=f S) (x:=f p) (c:=c)
    (σ:=f ∘ σ) (τ:=f ∘ τ) (k:=220*T) (h:=242*T)
    (oldHead e') (paidCollection Ω) (pad desc (by decide))
    q.live pin q.cut sets (sa.trans (by decide)) (by decide) (by decide)
    (pad (carryTr z yes) (by decide))
  exact pad (up.take (sa.trans (by decide)) s q t old) (by unfold T at cost ⊢;omega)

theorem literal (run : Upper.AtHead (Funded.inputs ps))
    (a : Transport ps) (sm : depth P ≤ 99)
    (guard : High.Up P (240*T)) : Raw ps P := by
  intro n Γ α W M L H t ρ j S u c x y p vp pin lx ly h
  have e := c.frame.head.origin
  have g := c.dom
  have k := pad (g.old c.frame.head.left) (show 0+0+2^115 ≤ T by decide)
  have arrow := Boxes.checkEdge a.boxes e g k (pad c.frame.checks.1 (by decide))
    (pad c.frame.checks.2 (by decide))
  let Q := entry (α 5) (ρ 1) (ρ 2)
  have i := Force.addContext Γ Q
  have live := Collection.Cross.atThree (Q:=fun z => Pf (Q::Γ) (.mem z S) T)
    (x:=x) (y:=y) (z:=ρ 1)
    (Order.extra Q (g.small c.frame.head.un lx))
    (Order.extra Q (g.small c.frame.head.un ly)) (Order.extra Q k)
  have links := Collection.Cross.atLinks (x:=x) (y:=y) (z:=ρ 1)
    (x':=x) (y':=y) (z':=ρ 2) (Order.extra Q (Collection.fixed e lx))
    (Order.extra Q (Collection.fixed e ly)) (get List.mem_cons_self)
  have top : High (Q::Γ) (id ∘ α) S :=
    ⟨ps,W,M,L,H,comp e i,Upper.move c.frame.head.high i,run,g.map i⟩
  have sent := takeBack (σ:=three x y (ρ 1)) (τ:=three x y (ρ 2))
    (P:=P) top a.run a.rooms a.paid (comp e i) (g.map i)
    (pad (Order.extra Q vp) (by decide)) (Order.extra Q pin)
    live links sm guard le_rfl (Order.extra Q h)
  exact pad (sent.inlineProof arrow) (by decide)

end Back
end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
end
