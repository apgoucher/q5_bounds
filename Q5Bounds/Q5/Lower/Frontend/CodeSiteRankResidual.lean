import Q5Bounds.Q5.Lower.Frontend.CodeSiteRankTrans

/-! # Remaining deductions for one named rank

Use the proved transitivity theorem and the three remaining region
components at the same name. The other rank tests can spend the full
budget. No additional fact about the chosen universe is assumed.
-/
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

/-- The parameters and their names are supplied by the listing,
including after any extension of the nineteen original slots. -/
structure Residual (Ω : List (HF.Formula 1)) : Prop where
  powers : Component Ω Line.powersF
  common : Component Ω Line.commonF
  omega : Component Ω Line.omegaF
  collection : Test Ω collectionF
  pure : ∀ a ∈ core, Test Ω (closedAt (PureZFCore.sentence a))
  choice : Test Ω (closedAt WholenessProof.choiceFormula)
  measure : Test Ω Measure.inRank

private theorem combineRegion {a b c d : HF.Formula 1}
    (sm : depth (andF a (andF b (andF c d))) ≤ 800) :
    Deriv [a,b,c,d] (andF a (andF b (andF c d))) (4*2^220) 72 ∧
    ∀ p ∈ [a,b,c,d], depth p ≤ 2^220 := by
  simp only [depth_and] at sm
  constructor
  · have ha : Deriv [a,b,c,d] a (4*2^220) 0 :=
      (Deriv.hyp List.mem_cons_self).enlarge (Nat.zero_le _) le_rfl
    have hb : Deriv [a,b,c,d] b (4*2^220) 0 :=
      (Deriv.hyp (.tail _ List.mem_cons_self)).enlarge (Nat.zero_le _) le_rfl
    have hc : Deriv [a,b,c,d] c (4*2^220) 0 :=
      (Deriv.hyp (.tail _ (.tail _ List.mem_cons_self))).enlarge (Nat.zero_le _) le_rfl
    have hd : Deriv [a,b,c,d] d (4*2^220) 0 :=
      (Deriv.hyp (.tail _ (.tail _ (.tail _ List.mem_cons_self)))).enlarge (Nat.zero_le _) le_rfl
    have u := hc.andI hd (by simp only [price,depth_and]; omega)
    have v := hb.andI u (by simp only [price,depth_and]; omega)
    exact ha.andI v (by simp only [price,depth_and]; omega)
  · intro p i
    simp only [List.mem_cons,List.not_mem_nil,or_false] at i
    rcases i with rfl|rfl|rfl|rfl <;> omega

attribute [local irreducible] Force.tr

theorem regionAt (powers : Component Ω Line.powersF) (common : Component Ω Line.commonF)
    (omega : Component Ω Line.omegaF) {α : Fin 19 → Fin n}
    (e : Force.extend α (expanded (target (site Ω))) Γ)
    {U W M} (u : Universe Γ α U W M) :
    Pf Γ (tr (targetSite α) (α 13) (fun _ => U) Line.regionF) (129*T) := by
  have go : Bundle.Ready Γ (targetSite α) (α 13) (fun _ => U)
      [Line.downF,Line.powersF,Line.commonF,Line.omegaF] (2^251) := by
    refine ⟨⟨fun p i => ?_⟩,Measure.Pinned.validAt e, fun _ => pad u.name (by decide)⟩
    rcases List.mem_cons.mp i with rfl | i
    · exact transitivePart Ω e u
    rcases List.mem_cons.mp i with rfl | i
    · exact powers e u
    rcases List.mem_cons.mp i with rfl | i
    · exact common e u
    obtain rfl := List.mem_singleton.mp i
    exact omega e u
  let Ξ := full (Joint.augment (baseList (site Ω)))
  have data := Measure.Pinned.siteAt e (setupSite (collectionInputs (Operation.base Ξ)))
  obtain ⟨der,sz⟩ := combineRegion (a:=Line.downF) (b:=Line.powersF)
    (c:=Line.commonF) (d:=Line.omegaF) Line.region_depth
  exact pad (go.force der le_rfl sz data.order (by decide)) (by decide)

theorem Residual.region (r : Residual Ω) : Test Ω Line.regionF := by
  intro n Γ α e U W M u
  exact pad (regionAt r.powers r.common r.omega e u) (by decide)

theorem Residual.tests (r : Residual Ω) : Tests Ω :=
  ⟨r.region,r.collection,r.pure,r.choice,r.measure⟩

theorem Residual.rank (r : Residual Ω) : atRank Ω rankF :=
  atRankOf r.tests

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing
end
