import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureGraphFn
import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureSeedSubset
import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureSeedBase

/-! Every forced element of the checked source ordinal has an image.
At the condition where a literal representative is available, transport
membership by the ground graph and use equality to restore the original
argument in the forced entry. -/
set_option pp.maxSteps 1300
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open GraphKit (depth)
open Measure.Pinned (targetSite validAt)
open Prepared.Bearing.HeadSite (expanded)
open Force (Pf T tr named get carry comp)
open private Listing.basis from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankDown

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {ps : List (HF.Formula 5)} {α : Fin 19 → Fin n}
  {S U G W M L H B p q x y z k J u v a b : Fin n} {t : Fin 6 → Fin n}
attribute [local irreducible] Force.tr Force.checkAt

open Force (pad carryValid carryEdge carryTr edge ap)
open Atoms.EqLogic (memAt eqAt carryEq carryActive)
open Foundation (carryMem)
open private Listing.atomicAt from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankTrans
open private Union.botAt from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankUnionIntro
attribute [local irreducible] memAt eqAt

theorem Head.memberLast (h : Head ps Γ α W M L H t B k)
    (vp : Pf Γ (Force.valid (targetSite α) p) 512)
    (pin : Pf Γ (edge (targetSite α) p (α 13)) (4*T))
    (na : Pf Γ (named (targetSite α) a) T)
    (ha : Pf Γ (memAt (targetSite α) p a (t 0)) (2*T)) :
    Pf Γ (memAt (targetSite α) p a (t 5)) (53*T) := by
  have r := Force.allE (u:=HF.Formula.imp (.mem 0 1) (.mem 0 (2 : Fin 3)))
    (by decide) h.firstSubsetLast na
  let σ : Fin 3 → Fin n := Fin.cases a (two (t 0) (t 5))
  have z : Pf Γ (tr (targetSite α) p σ (.mem 0 1)) (4*T) := by
    rw [Listing.atomicAt]
    exact pad ha (by decide)
  have o := Force.mp (a:=.mem 0 1) (b:=.mem 0 2) (by decide) r (pad vp (by decide)) pin z
  rw [Listing.atomicAt] at o
  exact pad o (by decide)

theorem Image.atImage (h : Head ps Γ α W M L H t B k)
    (dom : Collection.Domain Γ α W M L S) (atom : Atomic Γ α S)
    (graph : GraphOn Γ α S (t 5) J) (link : Pf Γ (entry (α 5) (t 0) u) T)
    (vp : Pf Γ (Force.valid (targetSite α) p) 512)
    (pin : Pf Γ (edge (targetSite α) p (α 13)) (4*T))
    (nx : Pf Γ (named (targetSite α) x) 512)
    (na : Pf Γ (named (targetSite α) a) T)
    (sa : Pf Γ (.mem a S) 0) (ab : Pf Γ (entry (α 5) a b) 0)
    (nb : Pf Γ (named (targetSite α) b) 0)
    (xa : Pf Γ (eqAt (targetSite α) p x a) 512)
    (act : Pf Γ (Atoms.EqLogic.active (targetSite α) p a (t 0)) 512) :
    Pf Γ (memAt (targetSite α) p b u) (270*T) ∧
    Pf Γ (tr (targetSite α) p (three J x b) (entry 0 1 2)) (301*T) := by
  have A := Listing.basis h.origin
  have va := Decide.childMember A vp act
  have m := atom.mem (Force.sameContext Γ) p a (t 0) b u (pad vp (by decide)) pin
    (pad sa (by decide)) (pad (dom.old h.right) (by decide)) (pad ab (by decide)) link
    (pad va (by decide))
  have row := graph.row (Force.sameContext Γ) p a b (pad vp (by decide)) pin
    (pad sa (by decide)) na (pad nb (by decide)) (pad ab (by decide))
    (pad (h.memberLast vp pin na (pad va (by decide))) (by decide))
  have r := Collection.relate A vp (pad graph.live (by decide)) (pad nx (by decide))
    (pad nb (by decide)) (pad graph.live (by decide)) na
    (pad (ap (A.here.refl p J) vp) (by decide)) (pad xa (by decide))
  have y := Collection.changeSlots (P:=entry 0 1 2) A vp r.flip (by decide +kernel) row
  exact ⟨m,pad y (by decide)⟩

theorem Image.forcedTotal (h : Head ps Γ α W M L H t B k)
    (dom : Collection.Domain Γ α W M L S) (atom : Atomic Γ α S)
    (graph : GraphOn Γ α S (t 5) J) (link : Pf Γ (entry (α 5) (t 0) u) T)
    (_live : Pf Γ (named (targetSite α) u) T) :
    Pf Γ (tr (targetSite α) (α 13) (three J (t 0) u) (Image.total 0 1 2)) (319*T) := by
  unfold Image.total ex
  refine pad (Decide.forallI (d:=317*T+20) (by decide +kernel) ?_) (by decide)
  intro m₁ Γ₁ f₁ i x nx
  refine Decide.belowI (d:=317*T+10) (by decide +kernel) ?_
  intro m₂ Γ₂ f₂ j q vq qpin inL
  rw [Listing.atomicAt] at inL
  refine Decide.belowI (d:=317*T) (by decide +kernel) ?_
  intro m₃ Γ₃ f₃ l r vr rq no
  rw [Union.botAt]
  refine pad (Foundation.witness (k:=314*T) (carryMem l inL) vr rq ?_) (by decide)
  intro m₄ Γ₄ f₄ k' s a vs sr act xa
  let ij := comp i j
  let lk := comp l k'
  let e := comp ij lk
  have h₁ := h.map e
  have D := Listing.basis h₁.origin
  have sp := Collection.nextEdge D (carryValid k' vr) vs
    (pad (carryValid lk vq) (by decide)) sr (carryEdge k' rq)
  have pin := Foundation.chain D (validAt h₁.origin) (pad (carryValid lk vq) (by decide))
    (pad vs (by decide)) sp (carryEdge lk qpin)
  have old := h₁.right.child h₁.high.data act
  refine pad ((dom.map e).withImage (R:=a) (d:=304*T) h₁.origin
    ⟨pad old.low (by decide), pad old.live (by decide)⟩ ?_) (by decide)
  intro m₅ Γ₅ f₅ g b sa ab nb
  let w := comp e g
  let E := comp k' g
  have now := h.map w
  have st := carryValid g vs
  obtain ⟨mb,row⟩ := Image.atImage now (dom.map w) (atom.map w) (graph.map w) (carry w link) st
    (pad (carryEdge g pin) (by decide)) (carry (comp j (comp lk g)) nx)
    (pad (old.map g).live (by decide)) sa ab nb (carryEq g xa) (carryActive g act)
  refine pad (Decide.forbid (y:=b) (d:=302*T+9100) (by decide +kernel)
    (carryTr E no) (pad nb (by decide)) st (carryEdge g sr) ?_) (by decide)
  refine Decide.both (d:=302*T) (Listing.basis now.origin).order st
    (by decide) (by decide +kernel) ?_ ?_
  · rw [Listing.atomicAt]
    exact pad mb (by decide)
  · rw [entryAtSlots]
    exact pad row (by decide)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
end
