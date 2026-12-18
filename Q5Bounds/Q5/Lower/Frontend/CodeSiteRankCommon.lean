import Q5Bounds.Q5.Lower.Frontend.CodeSiteRankCommonProof

/-! # Force the common-bound proof at the named rank -/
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
open Prepared.Tag (closedAt)
open Force (Bundle tr)
open private Line.downF Line.commonF from Q5Bounds.Q5.Lower.Frontend.CodeRegion
open private Below belowOf targetMap atPair from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankTrans
variable {α : Fin 19 → Fin n} {P : HF.Formula 1}

attribute [local irreducible] Force.tr

def Short (Ω : List (HF.Formula 1)) (P : HF.Formula 1) : Prop :=
  ∀ {n} {Γ : List (HF.Formula n)} {α : Fin 19 → Fin n},
    Force.extend α (expanded (target (site Ω))) Γ →
    ∀ {U W M}, Universe Γ α U W M →
    Pf Γ (tr (targetSite α) (α 13) (fun _ => U) P) (2^250)

theorem Short.test (h : Short Ω P) : Test Ω P := by
  intro n Γ α e U W M u
  exact pad (h e u) (by decide)

private theorem downAt (Ω : List (HF.Formula 1)) : Short Ω Line.downF := by
  intro n Γ α e U W M u
  unfold Line.downF
  refine pad (Decide.forallI (d:=2^249+42) (of_decide_eq_true rfl) ?_) (by decide)
  intro m Δ f i x _
  refine Decide.forallI (d:=2^249+36) (of_decide_eq_true rfl) ?_
  intro k Θ g j y _
  have chain := comp (comp e i) j
  have q : Below Θ (targetSite (g ∘ f ∘ α)) (g (f U)) := belowOf chain ((u.map i).map j)
  rw [targetMap,targetMap]
  exact atPair (Fin.cases y (g ∘ Fin.cases x (f ∘ (fun _ : Fin 1 => U))))
    (g (f (α 13))) q

private theorem same (A : Foundation.Data Γ w) (h : Pf Γ (Force.valid w p) T)
    (σ : Fin 1 → Fin n) : Pf Γ (tr w p σ Common.refl) (2^250) := by
  unfold Common.refl
  refine pad (Decide.forallI (d:=T+1) (of_decide_eq_true rfl) ?_) (by decide)
  intro m Δ f i x _
  unfold tr
  have l := ap ((A.map i).here.refl (f p) x) (Force.carryValid i h)
  unfold Atoms.EqLogic.eqAt tr at l
  exact l

theorem common (pair : Short Ω (closedAt (PureZFCore.sentence .pairing)))
    (union : Short Ω (closedAt (PureZFCore.sentence .union))) : Component Ω Line.commonF := by
  intro n Γ α e U W M u
  let Ξ := full (Joint.augment (baseList (site Ω)))
  have data := Measure.Pinned.siteAt e (setupSite (collectionInputs (Operation.base Ξ)))
  have v := Measure.Pinned.validAt e
  have k : Bundle.Ready Γ (targetSite α) (α 13) (fun _ => U) Common.assumptions (2^250) := by
    refine ⟨⟨fun p i => ?_⟩,v, fun _ => pad u.name (by decide)⟩
    rcases List.mem_cons.mp i with rfl | i
    · exact downAt Ω e u
    rcases List.mem_cons.mp i with rfl | i
    · exact pair e u
    rcases List.mem_cons.mp i with rfl | i
    · exact union e u
    obtain rfl := List.mem_singleton.mp i
    exact same data v _
  exact pad (k.force Common.proof le_rfl Common.small data.order (by decide)) (by decide)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing
end
