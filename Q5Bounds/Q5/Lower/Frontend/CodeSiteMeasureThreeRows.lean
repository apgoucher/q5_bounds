import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureRegressionRepresentative
import Q5Bounds.Q5.Lower.Frontend.CodeSiteRankCollectionLogic

/-! # Three graph rows at a common refinement

Each choice yields a literal source and image, with an equality to
the initial argument and a forced trace entry. Retain the last choice
and descend the preceding two to its condition. Cut the composite
edge once, so persistence from the original condition uses the same
rank bound as persistence over two edges.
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

open private Listing.atomicAt from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankTrans

structure RowAt (Γ : List (HF.Formula n)) (α : Fin 19 → Fin n)
    (S J p a x b : Fin n) : Prop where
  live : Pf Γ (named (targetSite α) x) T
  image : Pf Γ (named (targetSite α) b) T
  old : Pf Γ (.mem x S) T
  link : Pf Γ (entry (α 5) x b) T
  same : Pf Γ (eqAt (targetSite α) p a x) (2*T)
  row : Pf Γ (tr (targetSite α) p (three J a b) (entry 0 1 2)) (310*T)

theorem Representative.atLower (z : Representative Γ α S J p a x b)
    (A : Foundation.Data Γ (targetSite α))
    (vp : Pf Γ (Force.valid (targetSite α) p) 512)
    (vq : Pf Γ (Force.valid (targetSite α) q) 512)
    (qp : Pf Γ (edge (targetSite α) q p) (T+5)) :
    RowAt Γ α S J q a x b := by
  have v := pad vp (show 512 ≤ T by decide)
  have u := pad vq (show 512 ≤ T by decide)
  have h : Pf Γ (tr (targetSite α) p (two a x) (.eq 0 1)) 512 := by
    rw [Collection.Cross.eqTr]
    exact z.same
  have t := Force.down A.order (by decide) v u qp h
  rw [Collection.Cross.eqTr] at t
  have row := Force.down A.order (by decide +kernel) v u qp z.row
  exact ⟨z.live,z.image,z.old,z.link,pad t (by decide),pad row (by decide +kernel)⟩

theorem Representative.here (z : Representative Γ α S J p a x b) :
    RowAt Γ α S J p a x b :=
  ⟨z.live,z.image,z.old,z.link,pad z.same (by decide),pad z.row (by decide)⟩

private theorem lower {w : Site n} (A : Foundation.Data Γ w)
    (vq : Pf Γ (Force.valid w q) 512) (vr : Pf Γ (Force.valid w r) 512)
    (rq : Pf Γ (edge w r q) (T+5)) (mem : Pf Γ (memAt w q g x) (56*T)) :
    Pf Γ (memAt w r g x) (60*T) := by
  have h : Pf Γ (tr w q (two g x) (.mem 0 1)) (56*T) := by
    rw [Listing.atomicAt]
    exact mem
  have k := Force.down A.order (by decide) (pad vq (by decide)) (pad vr (by decide)) rq h
  rw [Listing.atomicAt] at k
  exact pad k (by decide)

theorem TraceFrame.withThree {i : Fin n} (c : TraceFrame ps Γ α W M L H t ρ j S u)
    (vq : Pf Γ (Force.valid (targetSite α) q) 512)
    (qp : Pf Γ (edge (targetSite α) q (α 13)) 512)
    (na : Pf Γ (named (targetSite α) a) 512)
    (ng : Pf Γ (named (targetSite α) g) 512)
    (ni : Pf Γ (named (targetSite α) i) 512)
    (ma : Pf Γ (memAt (targetSite α) q a (t 5)) (56*T))
    (mg : Pf Γ (memAt (targetSite α) q g (t 5)) (56*T))
    (mi : Pf Γ (memAt (targetSite α) q i (t 5)) (56*T))
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ s x y z x' y' z', Pf Δ (Force.valid (targetSite (f ∘ α)) s) 512 →
      Pf Δ (edge (targetSite (f ∘ α)) s (f q)) (T+5) →
      RowAt Δ (f ∘ α) (f S) (f (ρ 5)) s (f a) x x' →
      RowAt Δ (f ∘ α) (f S) (f (ρ 5)) s (f g) y y' →
      RowAt Δ (f ∘ α) (f S) (f (ρ 5)) s (f i) z z' → Pf Δ .bot d) :
    Pf Γ .bot (max d (60*T) + 1300) := by
  refine pad (c.withRepresentative (d:=max d (60*T)+900) vq (pad qp (by decide)) na
    (pad ma (by decide)) ?_) (by omega)
  intro m Δ f e r x b vr rq left
  let h := c.map e
  have A := Listing.basis h.frame.head.origin
  have rp := Collection.nextEdge A (carryValid e vq) vr h.frame.ready.live rq (carryEdge e qp)
  have mg' := lower A (carryValid e vq) vr (pad rq (by decide)) (Foundation.carryMem e mg)
  refine pad (h.withRepresentative (d:=max d (60*T)+500) vr (pad rp (by decide)) (carry e ng)
    mg' ?_) (by omega)
  intro l Ξ k j' s y b' vs sr middle
  let ej := comp e j'
  let h' := c.map ej
  have B := Listing.basis h'.frame.head.origin
  have sq := Collection.nextEdge B (carryValid j' vr) vs (pad (carryValid ej vq) (by decide))
    sr (carryEdge j' rq)
  have sp := Foundation.chain B h'.frame.ready.live (pad (carryValid ej vq) (by decide))
    (pad vs (by decide)) sq (carryEdge ej qp)
  have mi' := lower B (carryValid ej vq) vs sq (Foundation.carryMem ej mi)
  refine pad (h'.withRepresentative (d:=max d (60*T)+80) vs (pad sp (by decide)) (carry ej ni)
    mi' ?_) (by omega)
  intro n' Ψ w u' v z b'' vv vs' right
  let ju := comp j' u'
  let all := comp ej u'
  let now := c.map all
  have D := Listing.basis now.frame.head.origin
  have vr' := Collection.nextEdge D (carryValid u' vs) vv (pad (carryValid ju vr) (by decide))
    vs' (carryEdge u' sr)
  let P := edge (targetSite (w ∘ k ∘ f ∘ α)) (w s) (w (k (f q)))
  have ix := Force.addContext Ψ P
  let all' := comp all ix
  let ux := comp u' ix
  let jux := comp ju ix
  have st := Order.extra P vv
  have D' : Foundation.Data (P::Ψ) (targetSite (w ∘ k ∘ f ∘ α)) := D.map ix
  have vq' := Collection.nextEdge D' (Order.extra P (carryValid (f:=w) u' vs)) st (pad (Order.extra P (carryValid (f:=w ∘ k ∘ f) all vq)) (by decide))
    (Order.extra P vs') (Force.get (d:=512) List.mem_cons_self)
  have out := go all' v (w (k x)) (w y) z (w (k b)) (w b') b'' st vq'
    ((left.map jux).atLower D' (carryValid jux vr) st (Order.extra P vr'))
    ((middle.map ux).atLower D' (carryValid ux vs) st (pad (Order.extra P vs') (by decide)))
    (right.map ix).here
  apply ((carryEdge u' sq).cut out).enlarge _ (by unfold T; omega)
  exact of_decide_eq_true rfl

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
end
