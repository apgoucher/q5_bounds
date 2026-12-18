import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureCompareLow

/-! # Reducing the ordinal trace to equality transfer on low representatives -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two)
open Measure.Pinned (targetSite validAt)
open Prepared.Bearing.HeadSite (expanded)
open Force (Pf T get ap pad comp checkAt named tr carryEdge carryValid)
open Atoms.EqLogic (memAt eqAt)
open Decide
open private basis from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankDown
open private Force.trRename from Q5Bounds.Q5.Lower.Frontend.CodeSetForceProof

namespace Checked

variable {n : Nat} {Γ : List (HF.Formula n)} {Ω : List (HF.Formula 1)}
    {α : Fin 19 → Fin n} {k l B W M x y p : Fin n} {ρ : Fin 7 → Fin n}

/-- The only graph action used in the exclusion of k from the lower listing.
The second argument is the actual representative found in the listing, so the
transfer needs only the fixed part of the graph and the image of k. -/
def Transfer (Γ : List (HF.Formula n)) (α : Fin 19 → Fin n) (k l : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ t y, Pf Δ (Force.valid (targetSite (f ∘ α)) t) 512 →
    Pf Δ (Force.edge (targetSite (f ∘ α)) t (f (α 13))) (2*T) →
    Inside Δ (targetSite (f ∘ α)) (f (α 12)) y (57+2^120) →
    Pf Δ (eqAt (targetSite (f ∘ α)) t (f k) y) 512 →
    Pf Δ (eqAt (targetSite (f ∘ α)) t (f l) y) (317*T)

private theorem same {w : Force.Site n} (A : Foundation.Data Γ w)
    (v : Pf Γ (Force.valid w p) 512)
    (h : Pf Γ (eqAt w p k y) 512)
    (r : Pf Γ (eqAt w p l y) (317*T)) :
    Pf Γ (eqAt w p k l) (318*T+100) := by
  have i := Force.addContext Γ (eqAt w p l y)
  have rev := (A.map i).symmetry (x:=l) (y:=y) (carryValid i v) (get List.mem_cons_self)
  have t := ap (ap (ap (A.here.trans p k y l) v) h) (rev.inlineProof r)
  exact pad t (by decide)

theorem fixed (e : Force.extend α (expanded (target (site Ω))) Γ)
    (u : Universe Γ α (ρ 0) W M)
    (transfer : Transfer Γ α (ρ 1) (ρ 2)) :
    Pf Γ (tr (targetSite α) (α 13) ρ (.imp (.mem 1 0) (.eq 1 2))) (319*T) := by
  refine pad (Decide.belowI (d:=318*T+2000) (by decide) ?_) (by decide)
  intro m Δ f i p vp le mem
  have A := (basis e).map i
  have h : Pf Δ (memAt (targetSite (f ∘ α)) p (f (ρ 1)) (f (ρ 0))) 512 := mem
  rw [show (HF.Formula.eq 1 2 : HF.Formula 7) = rename (two 1 2) (.eq 0 1) from rfl,
    Force.trRename,SetArithmetic.two_map]
  refine pad (regular (d:=318*T+1500) (σ:=two (f (ρ 1)) (f (ρ 2)))
    A vp (.eq 0 1) (by decide) ?_) (by decide)
  intro m' Θ g j q vq qp no
  rw [SetArithmetic.two_map] at no
  refine pad (Foundation.witness (k:=318*T+1000) (Foundation.carryMem j h) vq qp ?_)
    (by decide)
  intro m'' Ξ b t s y vs sq act eq
  have a := comp i (comp j t)
  have r := comp j t
  have D := (basis e).map a
  have vp' := carryValid r vp
  have vq' := carryValid t vq
  have v0 := carryValid a (validAt e)
  have qp' := carryEdge t qp
  have le' := carryEdge r le
  have z := Foundation.chain D (pad vp' (by decide)) (pad vq' (by decide))
    (pad vs (by decide)) sq qp'
  have sp := Foundation.chain D v0 (pad vp' (by decide)) (pad vs (by decide)) z le'
  have av := (u.map a).read (p:=s) (y:=y) act
  have next := transfer a s y vs (pad sp (by decide)) av eq
  have out := same D vs eq next
  exact pad (denyEq vs sq (carryNotEq (x:=g (f (ρ 1))) (y:=g (f (ρ 2))) t no) out) (by decide)

open Measure.Seed.Support.Pick (ordinals)
open Measure.Seed.Support.Pick.Comparison (heightAt)

/-- Both lower-listing hypotheses of rankAtHeight, at its common height. -/
theorem ordinalsAt (e : Force.extend α (expanded (target (site Ω))) Γ)
    (paid : ∀ a ∈ laws, closedAtInput a.sentence ∈ Ω)
    (induct : ∀ a ∈ Measure.Seed.Support.Pick.Comparison.rules, closedAtInput a.sentence ∈ Ω)
    (u : Universe Γ α (ρ 0) W M)
    (names : ∀ j, Pf Γ (named (targetSite α) (ρ j)) 512)
    (ck : Pf Γ (checkAt (ρ 1) (α 6)) 512)
    (cl : Pf Γ (checkAt (ρ 2) (α 8)) (318*T))
    (card : Pf Γ (tr (targetSite α) (α 13) ρ (Superhuge.uncountableCardinal 1)) (319*T))
    (transfer : Transfer Γ α (ρ 1) (ρ 2)) :
    Pf Γ (tr (targetSite α) (α 13) ρ (Q5Bounds.Theory.transitiveFormula 0)) (320*T) ∧
    Pf Γ (tr (targetSite α) (α 13) ρ (ordinals 0 1)) (320*T) := by
  exact heightAt e induct u (fun j => pad (names j) (by decide)) (pad ck (by decide)) cl card
    (pad (low (ρ:=ρ) e paid u ck (names 1)) (by decide)) (fixed e u transfer)

end Checked
end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing
end
