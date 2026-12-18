import Q5Bounds.Q5.Lower.Frontend.CodeSiteRankPowerSpec
import Q5Bounds.Q5.Lower.Frontend.CodeSiteRankUnionIntro

/-! # One equivalence for all ambient names -/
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
open Measure.Pinned (targetSite)
open Prepared.Bearing.HeadSite (expanded)
open Atoms.EqLogic (memAt active)
variable {α : Fin 19 → Fin n} {s r t z u v a j : Fin n}

open Force (tr valid edge carryValid carryEdge carryTr N)
open Atoms.EqLogic (eqAt memAt active carryEq)
open Foundation (carryMem)
open private Line.powersF from Q5Bounds.Q5.Lower.Frontend.CodeRegion
open private basis lower from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankDown
open private atomicAt targetMap from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankTrans
namespace Power
variable {b : Fin n}

open private Force.trRename from Q5Bounds.Q5.Lower.Frontend.CodeSetForceProof

def claim : HF.Formula 3 :=
  .all (Superhuge.both (.mem 0 1) (Superhuge.subset 0 2))

private theorem subAt (w : Site n) (p : Fin n) (σ : Fin 4 → Fin n) :
    tr w p σ (Superhuge.subset 0 2) = tr w p (two (σ 0) (σ 2)) query := by
  change tr w p σ (rename (two 0 2) query) = _
  rw [Force.trRename,SetArithmetic.two_map]

attribute [local irreducible] tr memAt eqAt

private theorem atName (σ : Fin 4 → Fin n) (A : Foundation.Data Γ w) (O : Force.Preorder Γ w)
    (rows : Rows Γ w u (σ 1)) (vp : Pf Γ (Force.valid w p) 512)
    (xu : Pf Γ (eqAt w p (σ 2) u) 512) (live : Pf Γ (named w (σ 0)) 512) :
    Pf Γ (tr w p σ (Superhuge.both (.mem 0 1) (Superhuge.subset 0 2)))
      (2^249+2^248+10000) := by
  unfold Superhuge.both
  refine pad (Decide.both (d:=2^249+2^248+26) A.order vp (by decide) (by decide) ?_ ?_) (by decide)
  · refine pad (belowI (d:=2^248) (by decide) ?_) (by decide)
    intro m Δ f i t vt tp yz
    rw [atomicAt] at yz
    rw [subAt]
    have r := (A.map i).lowerEq (carryValid i vp) vt tp (carryEq i (A.symmetry vp xu))
    exact forward (A.map i) (O.map i) (rows.map i) vt (pad r (by decide)) yz
  · refine belowI (d:=2^249+2^248+16) (by decide) ?_
    intro m Δ f i t vt tp h
    rw [subAt] at h
    rw [atomicAt]
    have r := (A.map i).lowerEq (carryValid i vp) vt tp (carryEq i xu)
    exact backward (A.map i) (rows.map i) vt (carry i live) (pad r (by decide)) h

theorem law (A : Foundation.Data Γ w) (O : Force.Preorder Γ w)
    (rows : Rows Γ w u z) (vp : Pf Γ (Force.valid w p) 512)
    (xu : Pf Γ (eqAt w p x u) 512) (U : Fin n) :
    Pf Γ (tr w p (Fin.cases z (two x U)) claim) (2^249+2^248+10006) := by
  unfold claim
  refine Decide.forallI (d:=2^249+2^248+10000) (by decide) ?_
  intro m Δ f i y live
  exact atName _ (A.map i) (O.map i) (rows.map i) (carryValid i vp) (carryEq i xu) live

open private Union.botAt Union.unionAssignment from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankUnionIntro

private def body : HF.Formula 3 := andF (.mem 0 2) claim

private theorem powerBody (req : Produce Ω)
    (e : Force.extend α (expanded (target (site Ω))) Γ)
    (u : Universe Γ α U W M)
    (hx : Pf Γ (memAt (targetSite α) p x U) 512) :
    Pf Γ (tr (targetSite α) p (two x U) (ex body)) (2^250+2^249+170) := by
  unfold ex
  refine Decide.belowI (d:=2^250+2^249+160) (by decide) ?_
  intro m Δ f i t vt tp no
  rw [Union.botAt]
  rw [targetMap,SetArithmetic.two_map] at no
  refine Foundation.witness (k:=2^250+2^249) (carryMem i hx) vt tp ?_
  intro l Λ g j q a vq qt active eq
  rw [targetMap,targetMap] at vq qt active eq
  have e' := comp (comp e i) j
  have u' := (u.map i).map j
  refine req e' u' a (u'.read active) ?_
  intro b Θ h k z low rows
  have E := comp e' k
  have D := basis E
  have r := carryTr (comp j k) no
  rw [targetMap,SetArithmetic.two_map] at r
  have v := carryValid k vq
  have w := carryEdge k qt
  rw [targetMap] at v w
  have mem := (u'.map k).force E low v
  let σ := two (h (g (f x))) (h (g (f U)))
  have yes : Pf Θ (tr (targetSite (h ∘ g ∘ f ∘ α)) (h q) (Fin.cases z σ) body)
      (2^249+2^248+20000) := by
    unfold body
    refine pad (Decide.both (d:=2^249+2^248+10006) D.order v (by decide) (by decide) ?_ ?_)
      (by decide)
    · rw [atomicAt]
      exact pad mem (by decide)
    · exact law D (Union.preorderAt E) rows v (carryEq k eq) (h (g (f U)))
  let P := named (targetSite (h ∘ g ∘ f ∘ α)) z
  have live : Pf (P :: Θ) P 512 := get List.mem_cons_self
  have denied := Decide.forbid (u:=body) (y:=z) (by decide) (Order.extra P r)
    live (Order.extra P v) (Order.extra P w) (Order.extra P yes)
  exact pad (denied.inlineProof low.live) (by decide)

theorem powersOf (req : Produce Ω) : Component Ω Line.powersF := by
  intro n Γ α e U W M u
  change Pf Γ (tr (targetSite α) (α 13) (fun _ => U)
    (.all (.imp (.mem 0 1) (ex body)))) (2^251)
  refine pad (Decide.forallI (d:=2^250+2^249+180) (by decide) ?_) (by decide)
  intro m Δ f i x _
  refine Decide.belowI (d:=2^250+2^249+170) (by decide) ?_
  intro l Λ g j p _ _ hx
  rw [atomicAt,targetMap,targetMap] at hx
  rw [targetMap,targetMap,Union.unionAssignment]
  exact powerBody (x:=g x) req (comp (comp e i) j) ((u.map i).map j) hx

end Power
end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing
end
