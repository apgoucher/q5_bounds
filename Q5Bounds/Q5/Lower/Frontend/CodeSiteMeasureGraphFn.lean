import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureGraphTwice

/-! # Functionality of the trace

At any refinement, open the two putative rows at a common lower
condition. Their literal inputs must be equal there. The forward
equality transfer identifies their literal images at the same point. -/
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

open Force (carryValid carryEdge carryTr ap)
open private Foundation.symmetric from Q5Bounds.Q5.Lower.Frontend.CodeForceSubstitution

theorem entryAtSlots {l : Nat} (w : Force.Site n) (p : Fin n) (σ : Fin l → Fin n) (g i j : Fin l) :
    tr w p σ (entry g i j) = tr w p (three (σ g) (σ i) (σ j)) (entry 0 1 2) := by
  change tr w p σ (rename (three g i j) (entry 0 1 2)) = _
  rw [Force.trRename,SetArithmetic.three_map]

theorem eqAtSlots {l : Nat} (w : Force.Site n) (p : Fin n) (σ : Fin l → Fin n) (i j : Fin l) :
    tr w p σ (.eq i j) = tr w p (two (σ i) (σ j)) (.eq 0 1) := by
  change tr w p σ (rename (two i j) (.eq 0 1)) = _
  rw [Force.trRename,SetArithmetic.two_map]

private theorem single (h : Resolve Γ α S U G)
    (e : Force.extend α (expanded (target (site Ω))) Γ)
    (jump : Atomic Γ α S)
    (vp : Pf Γ (Force.valid (targetSite α) p) 512)
    (pin : Pf Γ (edge (targetSite α) p (α 13)) (T+5))
    (nx : Pf Γ (named (targetSite α) x) T)
    (ny : Pf Γ (named (targetSite α) y) T)
    (nz : Pf Γ (named (targetSite α) z) T)
    (first : Pf Γ (tr (targetSite α) p (three G x y) (entry 0 1 2)) (2*T))
    (second : Pf Γ (tr (targetSite α) p (three G x z) (entry 0 1 2)) (2*T)) :
    Pf Γ (tr (targetSite α) p (two y z) (.eq 0 1)) (300*T) := by
  refine pad (Decide.regular (d:=290*T) (σ:=two y z) (Listing.basis e) vp
    (.eq 0 1) (by decide) ?_) (by decide)
  intro m Δ f i q vq qp no
  rw [SetArithmetic.two_map] at no
  have e' := comp e i
  have A := Listing.basis e'
  have v := carryValid i vp
  have link := Foundation.chain A (validAt e') (pad v (by decide)) (pad vq (by decide)) qp
    (carryEdge i pin)
  have l := carryTr i first
  have r := carryTr i second
  rw [SetArithmetic.three_map] at l r
  have ll := Force.down A.order (by decide) (pad v (by decide)) (pad vq (by decide))
    (pad qp (by decide)) l
  have rr := Force.down A.order (by decide) (pad v (by decide)) (pad vq (by decide))
    (pad qp (by decide)) r
  refine pad (Resolve.twice (h.map i) (d:=280*T) e' vq (pad link (by decide)) (carry i nx)
    (carry i ny) (carry i nx) (carry i nz) (pad ll (by decide)) (pad rr (by decide)) ?_)
    (by decide)
  intro l Ξ g j r a b c v vr rq pin' sa sc ab cv xa yb xc zv _ _ _ _
  have ij := comp i j
  have D := Listing.basis (comp e ij)
  have flip := ap (Foundation.symmetric D (pad vr (by decide)) (g (f x)) a) xa
  have same := ap (ap (ap (D.here.trans r a (g (f x)) c) vr) flip) xc
  have im := jump.eq ij r a c b v (pad vr (by decide)) pin' sa sc ab cv (pad same (by decide))
  have rev := ap (Foundation.symmetric D (pad vr (by decide)) (g (f z)) v) zv
  have matchLeft := ap (ap (ap (D.here.trans r (g (f y)) b v) vr) yb) im
  have result := ap (ap (ap (D.here.trans r (g (f y)) v (g (f z))) vr) matchLeft) rev
  have reject := Decide.carryNotEq (w:=(targetSite α).map f) j no
  exact pad (Decide.denyEq vr rq reject result) (by decide)

theorem Resolve.singleValued (h : Resolve Γ α S U G)
    (e : Force.extend α (expanded (target (site Ω))) Γ) (jump : Atomic Γ α S) :
    Pf Γ (tr (targetSite α) (α 13) (fun _ => G) (functional (0 : Fin 1))) (310*T) := by
  unfold functional
  refine pad (Decide.forallI (d:=300*T+32) (by decide) ?_) (by decide)
  intro m Δ f i x nx
  refine Decide.forallI (d:=300*T+26) (by decide) ?_
  intro l Ξ g j y ny
  refine Decide.forallI (d:=300*T+20) (by decide) ?_
  intro k Θ u a z nz
  refine Decide.belowI (d:=300*T+10) (by decide) ?_
  intro r Λ b c p vp pp first
  refine Decide.belowI (d:=300*T) (by decide) ?_
  intro s Δ' t d q vq qp second
  rw [entryAtSlots] at first second
  rw [eqAtSlots]
  have cd := comp c d
  have acd := comp a cd
  have jacd := comp j acd
  have all := comp i jacd
  have e' := comp e all
  have A := Listing.basis e'
  have va := pad (carryValid d vp) (show 512 ≤ T by decide)
  have link := Force.join A.order (validAt e') va (pad vq (by decide))
    (pad qp (by decide)) (pad (carryEdge d pp) (by decide))
  have r := carryTr d first
  rw [SetArithmetic.three_map] at r
  have p' := Force.down A.order (by decide) va (pad vq (by decide)) (pad qp (by decide)) r
  exact single (h.map all) e' (jump.map all) vq link
    (pad (carry jacd nx) (by decide)) (pad (carry acd ny) (by decide))
    (pad (carry cd nz) (by decide)) (pad p' (by decide)) (pad second (by decide))

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
end
