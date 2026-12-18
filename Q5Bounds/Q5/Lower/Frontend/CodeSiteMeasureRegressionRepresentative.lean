import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureSeedFrame
import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureSeedCuts
import Q5Bounds.Q5.Lower.Frontend.CodeSiteRankCollection

/-! # Choosing an old representative and its image

A witness to membership in the fifth power gives a literal child in
the old domain. Keep its equality to the original name and force the
graph entry at that original name, so both are available after the
next refinement.
-/
set_option pp.maxSteps 1300
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open Measure.Pinned (targetSite)
open Force (Pf T Site tr named edge pad carry comp carryValid carryEdge carryTr)
open Atoms.EqLogic (memAt eqAt carryEq carryActive)
open private Listing.basis from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankDown

variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {ps : List (HF.Formula 5)} {α : Fin 19 → Fin n}
  {S W M L H p q r s a g x y b u j J : Fin n} {t : Fin 6 → Fin n} {ρ : Fin 7 → Fin n}
attribute [local irreducible] Force.tr memAt eqAt

structure Representative (Γ : List (HF.Formula n)) (α : Fin 19 → Fin n)
    (S J p a x b : Fin n) : Prop where
  live : Pf Γ (named (targetSite α) x) T
  image : Pf Γ (named (targetSite α) b) T
  old : Pf Γ (.mem x S) T
  link : Pf Γ (entry (α 5) x b) T
  same : Pf Γ (eqAt (targetSite α) p a x) 512
  row : Pf Γ (tr (targetSite α) p (three J a b) (entry 0 1 2)) (301*T)

theorem Representative.map (z : Representative Γ α S J p a x b) (i : Force.extend f Γ Δ) :
    Representative Δ (f ∘ α) (f S) (f J) (f p) (f a) (f x) (f b) := by
  have row := carryTr i z.row
  rw [SetArithmetic.three_map] at row
  exact ⟨carry i z.live,carry i z.image,carry i z.old,carry i z.link,carryEq i z.same,row⟩

private theorem atChild (c : TraceFrame ps Γ α W M L H t ρ j S u)
    (vp : Pf Γ (Force.valid (targetSite α) p) 512)
    (pin : Pf Γ (edge (targetSite α) p (α 13)) (4*T))
    (na : Pf Γ (named (targetSite α) a) 512)
    (nx : Pf Γ (named (targetSite α) x) T)
    (sx : Pf Γ (.mem x S) 0) (xb : Pf Γ (entry (α 5) x b) 0)
    (nb : Pf Γ (named (targetSite α) b) 0)
    (ax : Pf Γ (eqAt (targetSite α) p a x) 512)
    (act : Pf Γ (Atoms.EqLogic.active (targetSite α) p x (t 5)) 512) :
    Representative Γ α S (ρ 5) p a x b := by
  have A := Listing.basis c.frame.head.origin
  have mem := Decide.childMember A vp act
  have row := c.graph.row (Force.sameContext Γ) p x b (pad vp (by decide)) pin
    (pad sx (by decide)) nx (pad nb (by decide)) (pad xb (by decide)) (pad mem (by decide))
  have r := Collection.relate A vp (pad c.graph.live (by decide)) (pad na (by decide))
    (pad nb (by decide)) (pad c.graph.live (by decide)) nx
    (pad (Force.ap (A.here.refl p (ρ 5)) vp) (by decide)) (pad ax (by decide))
  have moved := Collection.changeSlots (P:=entry 0 1 2) A vp r.flip (by decide +kernel) row
  exact ⟨nx,pad nb (by decide),pad sx (by decide),pad xb (by decide),ax,pad moved (by decide)⟩

theorem TraceFrame.withRepresentative (c : TraceFrame ps Γ α W M L H t ρ j S u)
    (vq : Pf Γ (Force.valid (targetSite α) q) 512)
    (pin : Pf Γ (edge (targetSite α) q (α 13)) (2*T))
    (na : Pf Γ (named (targetSite α) a) 512)
    (mem : Pf Γ (memAt (targetSite α) q a (t 5)) (60*T))
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ r x b, Pf Δ (Force.valid (targetSite (f ∘ α)) r) 512 →
      Pf Δ (edge (targetSite (f ∘ α)) r (f q)) 512 →
      Representative Δ (f ∘ α) (f S) (f (ρ 5)) r (f a) x b → Pf Δ .bot d) :
    Pf Γ .bot (max d (60*T) + 400) := by
  have A := Listing.basis c.frame.head.origin
  have self := Force.self A.order (pad vq (by decide))
  refine pad (Foundation.witness (k:=max d (60*T)+200) mem (pad vq (by decide)) self ?_)
    (by unfold T; omega)
  intro m Δ f i r x vr rq act ax
  let now := c.map i
  have old := (now.frame.head.chain.inside 5).child now.dom.data act
  have rp := Collection.nextEdge (Listing.basis now.frame.head.origin) (carryValid i vq) vr
    now.frame.ready.live rq (carryEdge i pin)
  refine pad (now.dom.withImageCut (R:=x) (d:=d) now.frame.head.origin
    ⟨pad old.low (by decide),pad old.live (by decide)⟩ ?_) (by unfold T; omega)
  intro l Ξ k e b sx xb nb
  let ie := comp i e
  have v := carryValid e vr
  exact go ie (k r) (k x) b v (carryEdge e rq)
    (atChild (c.map ie) v (pad (carryEdge e rp) (by decide)) (carry ie na)
      (pad (old.map e).live (by decide)) sx xb nb (carryEq e ax) (carryActive e act))

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
end
