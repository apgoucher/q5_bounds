import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureResidueSend
import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureRegressionRepresentative
import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureRegressionBounds
import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureFirstEdge
import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureSeedTotal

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

open Superhuge (subset both)
open Two (domain orderType)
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

open private Listing.atomicAt from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankTrans

theorem TraceFrame.pointed {m : Fin n} (c : TraceFrame ps Γ α W M L H t ρ j S u)
    (check : Checked.Card.FirstCheck Γ α m)
    (live : Inside Γ (targetSite α) L m 0) (ms : Pf Γ (.mem m S) T)
    (arrow : Pf Γ (entry (α 5) m (ρ 2)) (21*T)) :
    Pf Γ (tr (targetSite α) (α 13) (two (ρ 6) m) (Two.orderType 0 1)) (320*T+5) := by
  obtain ⟨θ,_,_,_,lt,cm⟩ := check
  have r := c.frame.head
  have e := r.origin
  have A := Listing.basis e
  have v := c.frame.ready.live
  have self := Force.self A.order v
  have n := pad live.live (show 0 ≤ T by decide)
  have old := pad (c.dom.old r.right) (show 0+0+2^115 ≤ T by decide)
  rw [c.frame.slot] at old
  have col := collectionInputs (Operation.base (full (Joint.augment (baseList (site (Funded.inputs ps))))))
  let σ := slots (ρ 0) m (ρ 2) j (ρ 6)
  have mem := Measure.Seed.Support.firstEdgeAtHead σ e col v lt cm c.frame.checks.2
  rw [Listing.atomicAt] at mem
  have mem' : Pf Γ (memAt (targetSite α) (α 13) m (t 0)) (2*T) := by
    rw [c.frame.slot]; exact pad mem (by decide)
  have fifth : Pf Γ (memAt (targetSite α) (α 13) m (t 5)) (54*T) := by
    let B := Force.valid (targetSite α) (α 13)
    have i := Force.addContext Γ B
    have yes := (r.map i).memberLast (p:=α 13) (a:=m) (get List.mem_cons_self)
      (pad (Order.extra B self) (by decide)) (Order.extra B n) (Order.extra B mem')
    exact pad (yes.inlineProof v) (by decide)
  let P := entry (α 5) m (ρ 2)
  have i := Force.addContext Γ P
  have l : Pf (P::Γ) P T := get List.mem_cons_self
  have row := c.graph.row i (α 13) m (ρ 2) (Order.extra P v)
    (pad (Order.extra P self) (by decide)) (Order.extra P ms) (Order.extra P n)
    (Order.extra P (c.frame.ready.names 2)) l (pad (Order.extra P fifth) (by decide))
  have val := c.atom.mem i (α 13) m (ρ 2) (ρ 2) u (Order.extra P v)
    (pad (Order.extra P self) (by decide)) (Order.extra P ms) (Order.extra P old) l
    (pad (Order.extra P c.link) (by decide)) (pad (Order.extra P mem) (by decide))
  have point := c.witness.points i m (Order.extra P n)
    (by rw [Listing.atomicAt]; exact pad (Order.extra P mem) (by decide))
    (by rw [Listing.atomicAt]; exact pad val (by decide)) (pad row (by decide))
  have sz := lowTr (a:=Two.orderType (0 : Fin 2) 1) (targetSite (id ∘ α))
    (id (α 13)) (two (id (ρ 6)) m) (by decide +kernel)
  apply (arrow.cut point).enlarge _ (by decide)
  have k : depth (entry (α 5) m (ρ 2)) = 24 := rfl
  simp only [price,Force.K,depth]
  omega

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
    obtain ⟨m,check,nm,ms,km,mt⟩ := now.checkPair a
    have law := now.send a vp link rep.live rep.old rep.link rep.same km
    have ot := Force.down A.order (by decide +kernel) live vp' link (now.pointed check nm ms mt)
    have sub := Force.down A.order (by decide +kernel) live vp' link now.witness.bound
    exact go e p y (g (f u)) vp' pq' ⟨rep.image,pad now.live (by decide),
      pad rep.row (by decide),⟨m,pad nm.live (by decide),pad law (by decide),
        pad ot (by decide +kernel)⟩,pad sub (by decide +kernel)⟩
  apply ((z.frame.ready.names 4).cut bad).enlarge _ (by decide)
  simp only [price,Force.named,depth,Force.K]
  decide +kernel

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
end
