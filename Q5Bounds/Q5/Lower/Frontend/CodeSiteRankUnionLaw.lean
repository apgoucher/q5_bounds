import Q5Bounds.Q5.Lower.Frontend.CodeSiteRankUnionForward
import Q5Bounds.Q5.Lower.Frontend.CodeSiteRankUnionReverse
import Q5Bounds.Q5.Lower.Frontend.CodeSiteRankUnionPreorder

/-! # The forced membership equivalence for a single two-step name -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two)
open GraphKit (depth depth_and depth_ex depth_rename)
open Order.Compose (Hit Goal done level)
open Force (Pf K T Site named get ap pad carry comp)
open Decide
open Decide.CheckSeparation (describe takeTest useFilter carryDescription)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d h : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m} {Ω : List (HF.Formula 1)}
  {W κ L b M U x y c p : Fin n} {q : HF.Formula n}

open Prepared.Tag
open Prepared.Bearing.HeadSite (expanded)
open Measure.Pinned (targetSite)
open Force (Bundle tr)
open private Line.downF Line.powersF Line.commonF Line.omegaF
  from Q5Bounds.Q5.Lower.Frontend.CodeRegion

open Force (valid edge carryValid carryEdge N)
open Atoms.EqLogic (eqAt memAt carryEq)
open SetArithmetic (three)
variable {s r t z u v a b j : Fin n} {α : Fin 19 → Fin n}

namespace Union
open Atoms.EqLogic (active)

open private basis from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankDown
open private atomicAt targetMap from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankTrans
open private Force.trRename from Q5Bounds.Q5.Lower.Frontend.CodeSetForceProof

private def RHS : HF.Formula 4 := rename (three 0 2 3) query
private theorem readRHS (w : Site n) (p : Fin n) (σ : Fin 4 → Fin n) :
    tr w p σ RHS = tr w p (three (σ 0) (σ 2) (σ 3)) query := by
  rw [RHS,Force.trRename,SetArithmetic.three_map]

attribute [local irreducible] Force.tr memAt eqAt

private theorem atName (e : Force.extend α (expanded (target (site Ω))) Γ)
    (σ : Fin 4 → Fin n) (h : Universe Γ α (σ 3) W M)
    (i : Compress Γ (targetSite α) u (σ 1)) (j : Expand Γ (targetSite α) u (σ 1))
    (l : Inside Γ (targetSite α) (α 12) u (57+2^120))
    (vp : Pf Γ (Force.valid (targetSite α) p) 512)
    (xu : Pf Γ (eqAt (targetSite α) p (σ 2) u) (T+4)) :
    Pf Γ (tr (targetSite α) p σ (Order.Compose.iffF (.mem 0 1) RHS)) (2^248+9110) := by
  have A := basis e
  refine Decide.both (σ:=σ) (a:=(HF.Formula.mem 0 1).imp RHS) (b:=RHS.imp (.mem 0 1))
    (d:=2^248+10) A.order vp (by decide) (by decide) ?_ ?_
  · refine belowI (d:=2^248) (by decide) ?_
    intro m Δ f k t vt tp mem
    rw [atomicAt] at mem
    rw [readRHS]
    have r := (A.map k).lowerEq (carryValid k vp) vt tp (carryEq k xu)
    rw [targetMap] at mem vt r ⊢
    exact forward (comp e k) (h.map k) (j.map k) (l.map k) vt (pad r (by decide)) mem
  · refine belowI (d:=2^248) (by decide) ?_
    intro m Δ f k t vt tp test
    rw [readRHS] at test
    rw [atomicAt]
    have r := (A.map k).lowerEq (carryValid k vp) vt tp (carryEq k xu)
    exact backward (A.map k) ((preorderAt e).map k) (i.map k) vt (pad r (by decide)) test

theorem law (e : Force.extend α (expanded (target (site Ω))) Γ)
    (h : Universe Γ α U W M) (i : Compress Γ (targetSite α) u z)
    (j : Expand Γ (targetSite α) u z)
    (l : Inside Γ (targetSite α) (α 12) u (57+2^120))
    (vp : Pf Γ (Force.valid (targetSite α) p) 512)
    (xu : Pf Γ (eqAt (targetSite α) p x u) 512) :
    Pf Γ (tr (targetSite α) p (Fin.cases z (two x U)) claim) (2^249) := by
  change Pf Γ (tr (targetSite α) p (Fin.cases z (two x U))
    (.all (.imp (.mem 0 3) (Order.Compose.iffF (.mem 0 1) RHS)))) _
  refine pad (Decide.forallI (d:=2^248+9120) (by decide) ?_) (by decide)
  intro m Δ f y a _
  refine belowI (d:=2^248+9110) (by decide) ?_
  intro k Ξ g r t vt tp _
  have D := ((basis e).map y).map r
  have v := carryValid r (carryValid y vp)
  have b := D.lowerEq v vt tp (carryEq r (carryEq y xu))
  rw [targetMap,targetMap] at vt b ⊢
  exact atName (comp (comp e y) r) _ ((h.map y).map r) (i.map (comp y r))
    (j.map (comp y r)) ((l.map y).map r) vt b

end Union

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing
end
