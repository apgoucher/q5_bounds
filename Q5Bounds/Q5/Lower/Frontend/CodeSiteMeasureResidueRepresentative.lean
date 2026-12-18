import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureResidueSend
import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureRegressionRepresentative
import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureRegressionBounds

/-! # Literal representatives of the selected domain

The domain is a subset of itself, hence belongs to the fifth power.
Refine to a literal active child and take its image under the ground
graph. Equality changes the argument in the trace entry and in the
domain law, while the ordinal image remains the one bounding the seed.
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

open Superhuge (subset domain orderType both)
open Force (edge carryValid carryEdge carryTr)
open Atoms.EqLogic (memAt eqAt active carryEq carryActive)
open Collection.Cross (Run ReadyRooms Boxes Up Down)
variable {x y p q S u : Fin n}

attribute [local irreducible] memAt eqAt

private theorem subsetSelf (c : Frame ps Γ α W M L H t ρ j)
    (vq : Pf Γ (Force.valid (targetSite α) q) 512) :
    Pf Γ (tr (targetSite α) q (two (ρ 4) (ρ 4)) (subset 0 1)) (3*T) := by
  let σ : Fin 1 → Fin n := fun _ => ρ 4
  have b : Bundle.Ready Γ (targetSite α) q σ [] (2*T) :=
    ⟨⟨fun _ h => False.elim (List.not_mem_nil h)⟩,pad vq (by decide),fun _ => c.ready.names 4⟩
  have s : Measure.Pr [] (rename (two 0 0) (subset 0 1) : HF.Formula 1) 6 :=
    Measure.Seed.selfSub 0 []
  have a := b.force s le_rfl (by simp) (Listing.basis c.head.origin).order le_rfl
  rw [Force.trRename,SetArithmetic.two_map] at a
  exact pad a (by decide)

theorem Frame.domainFifth (c : Frame ps Γ α W M L H t ρ j)
    (vq : Pf Γ (Force.valid (targetSite α) q) 512)
    (qp : Pf Γ (Force.edge (targetSite α) q (α 13)) 512) :
    Pf Γ (memAt (targetSite α) q (ρ 4) (t 5)) (56*T) := by
  let P := named (targetSite α) (ρ 4)
  have i := Force.addContext Γ P
  have h := (c.map i).subsetFifth (a:=ρ 4) (Order.extra P vq) (Order.extra P qp)
    (get List.mem_cons_self) (Order.extra P (subsetSelf c vq))
  exact pad (h.inlineProof (c.ready.names 4)) (by decide)

theorem TraceFrame.denseImages (c : TraceFrame ps Γ α W M L H t ρ j S u)
    (a : Transport ps) : DenseImages Γ (targetSite α) (α 13) ρ := by
  intro m Δ f i q vq qp go
  let P := named (targetSite (f ∘ α)) (f (ρ 4))
  have l := Force.addContext Δ P
  have z := c.map i
  have short : Pf (P::Δ) P 512 := get List.mem_cons_self
  have bad : Pf (P::Δ) .bot (320*T+11500) := by
    have pin := Order.extra P qp
    have v := Order.extra P vq
    refine pad ((z.map l).withRepresentative (a:=f (ρ 4)) (d:=320*T+11005)
      v (pad pin (by decide)) short (pad (Order.extra P (z.frame.domainFifth vq qp)) (by decide))
      ?_) (by decide)
    intro r Ξ g h p x y vp pq rep
    have e := comp l h
    have now := z.map e
    have A := Listing.basis now.frame.head.origin
    have vp' := pad vp (show 512 ≤ T by decide)
    have pq' := pad pq (show 512 ≤ T by decide)
    have live := now.frame.ready.live
    have link := Force.join A.order live (pad (carryValid e vq) (by decide))
      vp' pq' (pad (carryEdge e qp) (by decide))
    have law := now.send a vp link rep.live rep.old rep.link rep.same
    have sub := Force.down A.order (by decide +kernel) live vp' link now.witness.bound
    exact go e p y (g (f u)) vp' pq' ⟨rep.image,pad now.live (by decide),
      pad rep.row (by decide),pad law (by decide),pad sub (by decide +kernel)⟩
  apply ((z.frame.ready.names 4).cut bad).enlarge _ (by decide)
  simp only [price,Force.named,depth,Force.K]
  decide +kernel

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
end
