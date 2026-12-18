import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureGraph

/-! # Comparing two entries of the same trace

Open the first entry, lower the second entry to that condition,
then open it. All four equality proofs are retained at the final
refinement. This step is shared by functionality, injectivity and
the two directions of membership transfer. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open GraphKit (depth)
open Force (Pf T K tr named get pad comp carry edge)
open Atoms.EqLogic (memAt eqAt)
open Measure.Pinned (targetSite validAt)
open Prepared.Bearing.HeadSite (expanded)
open private Listing.basis from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankDown
open private Listing.atomicAt from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankTrans
open private Force.trRename from Q5Bounds.Q5.Lower.Frontend.CodeSetForceProof

variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {Ω : List (HF.Formula 1)} {α : Fin 19 → Fin n}
  {S U G W M L H B p q x y z : Fin n} {t : Fin 6 → Fin n}

attribute [local irreducible] Force.tr Force.checkAt memAt eqAt

open Force (carryValid carryEdge carryTr)
open Atoms.EqLogic (carryEq)
variable {t' : Fin n}

private theorem lowerRow {w : Force.Site n} (A : Foundation.Data Γ w)
    (vp : Pf Γ (Force.valid w p) 512) (vq : Pf Γ (Force.valid w q) 512)
    (qp : Pf Γ (edge w q p) (2*T))
    (h : Pf Γ (tr w p (three G x y) (entry 0 1 2)) (4*T)) :
    Pf Γ (tr w q (three G x y) (entry 0 1 2)) (60*T) := by
  let P := edge w q p
  have i := Force.addContext Γ P
  have a := Force.down (A.map i).order (by decide) (pad (carryValid i vp) (by decide))
    (pad (carryValid i vq) (by decide)) (get List.mem_cons_self) (Order.extra P h)
  exact pad (a.inlineProof qp) (by decide)

theorem Resolve.map (a : Resolve Γ α S U G) (i : Force.extend f Γ Δ) :
    Resolve Δ (f ∘ α) (f S) (f U) (f G) :=
  fun j => a (comp i j)

theorem Resolve.twice (h : Resolve Γ α S U G)
    (e : Force.extend α (expanded (target (site Ω))) Γ)
    (vp : Pf Γ (Force.valid (targetSite α) p) 512)
    (pin : Pf Γ (edge (targetSite α) p (α 13)) (2*T))
    (nx : Pf Γ (named (targetSite α) x) T)
    (ny : Pf Γ (named (targetSite α) y) T)
    (nz : Pf Γ (named (targetSite α) z) T)
    (nt : Pf Γ (named (targetSite α) t') T)
    (first : Pf Γ (tr (targetSite α) p (three G x y) (entry 0 1 2)) (4*T))
    (second : Pf Γ (tr (targetSite α) p (three G z t') (entry 0 1 2)) (4*T))
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ r a b c v, Pf Δ (Force.valid (targetSite (f ∘ α)) r) 512 →
        Pf Δ (edge (targetSite (f ∘ α)) r (f p)) (3*T) →
        Pf Δ (edge (targetSite (f ∘ α)) r (f (α 13))) (4*T) →
        Pf Δ (.mem a (f S)) T → Pf Δ (.mem c (f S)) T →
        Pf Δ (entry (f (α 5)) a b) T → Pf Δ (entry (f (α 5)) c v) T →
        Pf Δ (eqAt (targetSite (f ∘ α)) r (f x) a) (52*T) →
        Pf Δ (eqAt (targetSite (f ∘ α)) r (f y) b) (52*T) →
        Pf Δ (eqAt (targetSite (f ∘ α)) r (f z) c) (52*T) →
        Pf Δ (eqAt (targetSite (f ∘ α)) r (f t') v) (52*T) →
        Pf Δ (named (targetSite (f ∘ α)) a) T → Pf Δ (named (targetSite (f ∘ α)) b) T →
        Pf Δ (named (targetSite (f ∘ α)) c) T → Pf Δ (named (targetSite (f ∘ α)) v) T →
        Pf Δ .bot d) :
    Pf Γ .bot (max d (110*T) + 2^170) := by
  refine pad (h (d:=max d (100*T)+2^160) (Force.sameContext Γ) p x y vp nx ny
    (pad first (by decide)) ?_) (by unfold T; omega)
  intro m Δ f i q a b vq qp sa ab na nb _ xa yb
  have t := carryTr i second
  rw [SetArithmetic.three_map] at t
  have next := lowerRow (Listing.basis (comp e i)) (carryValid i vp) vq qp t
  refine h (d:=d) i q (f z) (f t') vq (carry i nz) (carry i nt) next ?_
  intro l Ξ g j r c v vr rq sc cv nc nv _ zc tv
  have ij := comp i j
  have A := Listing.basis (comp e ij)
  have p' := carryValid ij vp
  have q' := carryValid j vq
  have rp := Foundation.chain A (pad p' (by decide)) (pad q' (by decide))
    (pad vr (by decide)) rq (carryEdge j qp)
  have pin' := Foundation.chain A (validAt (comp e ij)) (pad p' (by decide))
    (pad vr (by decide)) rp (carryEdge ij pin)
  refine go ij r (g a) (g b) c v vr (pad rp (by decide)) (pad pin' (by decide))
    (carry j sa) sc (carry j ab) cv ?_ ?_ (pad zc (by decide)) (pad tv (by decide))
    (carry j na) (carry j nb) nc nv
  · exact pad (A.lowerEq q' vr rq (carryEq j xa)) (by decide)
  · exact pad (A.lowerEq q' vr rq (carryEq j yb)) (by decide)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
end
