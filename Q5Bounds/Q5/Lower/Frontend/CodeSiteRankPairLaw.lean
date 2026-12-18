import Q5Bounds.Q5.Lower.Frontend.CodeSiteRankPairForward
import Q5Bounds.Q5.Lower.Frontend.CodeSiteRankPairReverse
import Q5Bounds.Q5.Lower.Frontend.CodeSiteRankPairIntro

/-! # One pair name and both directions of its membership law -/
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

open Order.Compose (iffF)
open private atomicAt from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankTrans
namespace PairRows

private theorem casesAt (w : Site n) (p : Fin n) (σ : Fin 5 → Fin n) :
    tr w p σ (orF (.eq 0 3) (.eq 0 2)) =
    tr w p (three (σ 0) (σ 3) (σ 2)) (orF (.eq 0 1) (.eq 0 2)) := rfl

attribute [local irreducible] Force.tr memAt eqAt

private theorem point (A : Foundation.Data Γ w) (E : Order.EqEnv Γ)
    (σ : Fin 5 → Fin n) (rows : PairRows Γ a b (σ 1)) (vp : Pf Γ (Force.valid w p) 512)
    (xa : Pf Γ (eqAt w p (σ 3) a) (T+4)) (yb : Pf Γ (eqAt w p (σ 2) b) (T+4)) :
    Pf Γ (tr w p σ (iffF (.mem 0 1) (orF (.eq 0 3) (.eq 0 2)))) (2^247+9110) := by
  unfold iffF
  refine Decide.both (σ:=σ)
    (a:=(HF.Formula.mem 0 1).imp (orF (.eq 0 3) (.eq 0 2)))
    (b:=(orF (.eq 0 3) (.eq 0 2)).imp (.mem 0 1)) (d:=2^247+10) A.order vp (by decide) (by decide) ?_ ?_
  · refine belowI (d:=2^247) (by decide) ?_
    intro m Δ f i t vt tp h
    rw [atomicAt] at h
    rw [casesAt]
    have D := A.map i
    have l := D.lowerEq (carryValid i vp) vt tp (carryEq i xa)
    have r := D.lowerEq (carryValid i vp) vt tp (carryEq i yb)
    exact forward D (E.map i) (rows.map i) vt (pad l (by decide)) (pad r (by decide)) h
  · refine belowI (d:=2^247) (by decide) ?_
    intro m Δ f i t vt tp h
    rw [casesAt] at h
    rw [atomicAt]
    have D := A.map i
    have l := D.lowerEq (carryValid i vp) vt tp (carryEq i xa)
    have r := D.lowerEq (carryValid i vp) vt tp (carryEq i yb)
    exact backward D (E.map i) (rows.map i) vt (pad l (by decide)) (pad r (by decide)) h

private theorem guarded (A : Foundation.Data Γ w) (E : Order.EqEnv Γ)
    (rows : PairRows Γ a b z) (vp : Pf Γ (Force.valid w p) 512)
    (xa : Pf Γ (eqAt w p x a) 512) (yb : Pf Γ (eqAt w p y b) 512) (U : Fin n) :
    Pf Γ (tr w p (Fin.cases z (Fin.cases y (two x U))) PairClaim) (2^247+9126) := by
  unfold PairClaim
  refine Decide.forallI (d:=2^247+9120) (by decide) ?_
  intro m Δ f i u _
  refine belowI (d:=2^247+9110) (by decide) ?_
  intro l Ξ g j t vt tp _
  have D := (A.map i).map j
  have v := carryValid j (carryValid i vp)
  have l := D.lowerEq v vt tp (carryEq j (carryEq i xa))
  have r := D.lowerEq v vt tp (carryEq j (carryEq i yb))
  exact point D ((E.map i).map j) _ ((rows.map i).map j) vt l r

theorem law (A : Foundation.Data Γ w) (E : Order.EqEnv Γ)
    (rows : PairRows Γ a b z) (vp : Pf Γ (Force.valid w p) 512)
    (xa : Pf Γ (eqAt w p x a) (2^245)) (yb : Pf Γ (eqAt w p y b) (2^245)) (U : Fin n) :
    Pf Γ (tr w p (Fin.cases z (Fin.cases y (two x U))) PairClaim) (2^248) := by
  have i := Force.addContext Γ (eqAt w p x a)
  have j := Force.addContext (eqAt w p x a :: Γ) (eqAt w p y b)
  have ans := guarded (x:=x) (y:=y) ((A.map i).map j) ((E.map i).map j)
    ((rows.map i).map j) (carryValid j (carryValid i vp))
    (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self) U
  exact pad ((ans.inlineProof (Order.extra _ yb)).inlineProof xa) (by decide)

end PairRows

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing
end
