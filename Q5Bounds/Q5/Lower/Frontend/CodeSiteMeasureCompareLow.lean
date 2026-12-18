import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureCompare
import Q5Bounds.Q5.Lower.Frontend.CodeSiteBoundedNameUse
import Q5Bounds.Q5.Lower.Frontend.ForcingCheckLow
import Q5Bounds.Q5.Lower.Frontend.CodeDecideGround
import Q5Bounds.Q5.Lower.Frontend.CodeDecideChildren

/-! # The lower listing contains every forced member of the check of κ -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open GraphKit (depth)
open SetArithmetic (rename two)
open Measure.Pinned (targetSite)
open Prepared.Bearing.HeadSite (expanded)
open Force (Pf T get ap pad carry carryValid comp checkAt named tr)
open Atoms.EqLogic (memAt eqAt)
open Decide
open Hierarchy.FirstHead.CheckLow (lowAt lowDepth)
open Order.Compose (Hit small)
open private basis from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankDown
open private Decide.openChild from Q5Bounds.Q5.Lower.Frontend.CodeDecideGround
open private Force.trRename from Q5Bounds.Q5.Lower.Frontend.CodeSetForceProof

namespace Checked

variable {n : Nat} {Γ : List (HF.Formula n)} {Ω : List (HF.Formula 1)}
    {α : Fin 19 → Fin n} {k B W M x y p : Fin n} {ρ : Fin 7 → Fin n}

abbrev laws := Hierarchy.FirstHead.CheckLow.rules

attribute [local irreducible] checkAt

/-- The actual active child of k is a check of some ground element of κ.
The rank induction is specialised after this element is supplied. -/
private theorem bound (u : Universe Γ α B W M) (r : GroundRules.Ready Γ laws)
    (ck : Pf Γ (checkAt k (α 6)) 512)
    (a : Pf Γ (Atoms.EqLogic.active (targetSite α) p y k) 512) : Pf Γ (.mem y (α 12)) (4*T) := by
  have c : Pf Γ (childAt y (α 6)) J :=
    pad (Graph.decode u.data.low.ground.equality ck a) (by decide)
  refine pad (Decide.openChild (d:=2*T) (P:=.mem y (α 12)) c (of_decide_eq_true rfl) ?_)
    (by decide)
  intro Δ i m v
  have A := (u.map i).data.low
  have h := lowAt (r.map i) A.reg A.lev
  have b := (Hit.mk h (small (lowDepth ..))).atSlot 0
  rw [Hierarchy.FirstHead.CheckLow.renClaim] at b
  have t := (b.ap m).atSlot y.succ
  rw [rename,Decide.renCheck] at t
  exact pad (t.ap v).pf (by decide)

private theorem activeMember (e : Force.extend α (expanded (target (site Ω))) Γ)
    (u : Universe Γ α B W M) (r : GroundRules.Ready Γ laws)
    (ck : Pf Γ (checkAt k (α 6)) 512) (nk : Pf Γ (named (targetSite α) k) 512)
    (v : Pf Γ (Force.valid (targetSite α) p) 512)
    (a : Pf Γ (Atoms.EqLogic.active (targetSite α) p y k) 512)
    (eq : Pf Γ (eqAt (targetSite α) p x y) 512) :
    Pf Γ (memAt (targetSite α) p x B) (16*T) := by
  have i : Force.extend id Γ Γ := Atoms.EqLogic.keep fun _ h => h
  have inside : Inside Γ (targetSite α) (α 12) y (4*T) :=
    ⟨bound u r ck a, u.closure i p k y v nk a⟩
  have m := u.force e inside v
  have A := basis e
  exact pad (Decide.transport A v (A.symmetry v eq) (ap (A.here.refl p B) v) m) (by decide)

private theorem member (e : Force.extend α (expanded (target (site Ω))) Γ)
    (u : Universe Γ α B W M) (r : GroundRules.Ready Γ laws)
    (ck : Pf Γ (checkAt k (α 6)) 512) (nk : Pf Γ (named (targetSite α) k) 512)
    (v : Pf Γ (Force.valid (targetSite α) p) 512)
    (m : Pf Γ (memAt (targetSite α) p x k) 512) :
    Pf Γ (memAt (targetSite α) p x B) (20*T) := by
  refine pad (regular (d:=18*T) (σ:=two x B) (basis e) v (.mem 0 1) (by decide) ?_)
    (by decide)
  intro j Δ f i q vq l no
  rw [SetArithmetic.two_map] at no
  refine pad (Foundation.witness (k:=17*T) (Foundation.carryMem i m) vq l ?_) (by decide)
  intro j' Θ g t s y vs sq active' eq
  have a := comp i t
  have ck' := carryCheck a ck
  have nk' := carry a nk
  have h := activeMember (k:=g (f k)) (x:=g (f x)) (comp e a) (u.map a) (r.map a)
    ck' nk' vs active' eq
  exact pad (denyMem vs sq (carryNotMem (x:=f x) (y:=f B) t no) h) (by decide)

/-- Forced inclusion at the original condition, with no graph transfer assumption. -/
theorem low (e : Force.extend α (expanded (target (site Ω))) Γ)
    (paid : ∀ a ∈ laws, closedAtInput a.sentence ∈ Ω)
    (u : Universe Γ α (ρ 0) W M)
    (ck : Pf Γ (checkAt (ρ 1) (α 6)) 512) (nk : Pf Γ (named (targetSite α) (ρ 1)) 512) :
    Pf Γ (tr (targetSite α) (α 13) ρ (Measure.low 0 1)) (20*T+16) := by
  have r : GroundRules.Ready Γ laws := fun a h =>
    BoundedName.receipt e (paid a h) a List.mem_cons_self
  unfold Measure.low
  refine Decide.forallI (d:=20*T+10) (by decide) ?_
  intro m Δ f i x _
  refine Decide.belowI (d:=20*T) (by decide) ?_
  intro l Θ g j q v _ h
  have a := comp i j
  have ck' := carryCheck a ck
  have nk' := carry a nk
  exact member (x:=g x) (p:=q) (k:=g (f (ρ 1))) (comp e a) (u.map a) (r.map a)
    ck' nk' v h

end Checked
end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing
end
