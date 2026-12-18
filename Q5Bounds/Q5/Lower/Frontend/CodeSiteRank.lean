import Q5Bounds.Q5.Lower.Frontend.CodeSiteRankData
import Q5Bounds.Q5.Lower.Frontend.CodeSiteTagRank
import Q5Bounds.Q5.Lower.Frontend.CodeSiteBuildWork

/-! # Discharge the rank witnesses in the lookup plan

All five kinds of deductions have the same ground interpretation.
The canonical name, its rank and its defining law are supplied by
withUniverse, irrespective of the witnesses used by the deductions.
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
open Prepared.Bearing.HeadSite (expanded atHead)
open Measure.Pinned (targetSite)
open Force (Bundle tr)
open private Line.Ground.depth_bound from Q5Bounds.Q5.Lower.Frontend.CodeLineGround
variable {P : HF.Formula 1} {α : Fin 19 → Fin n}
attribute [local irreducible] Force.tr

/-- Allow 320T for the measure tests and T for the local cuts.
The final assembly still fits strictly below 384T. -/
abbrev cost := 321 * T

def Test (Ω : List (HF.Formula 1)) (P : HF.Formula 1) : Prop :=
  ∀ {n} {Γ : List (HF.Formula n)} {α : Fin 19 → Fin n},
    Force.extend α (expanded (target (site Ω))) Γ →
    ∀ {U W M}, Universe Γ α U W M →
    Pf Γ (tr (targetSite α) (α 13) (fun _ => U) P) cost

structure Tests (Ω : List (HF.Formula 1)) : Prop where
  region : Test Ω Line.regionF
  collection : Test Ω collectionF
  pure : ∀ a ∈ core, Test Ω (closedAt (PureZFCore.sentence a))
  choice : Test Ω (closedAt WholenessProof.choiceFormula)
  measure : Test Ω Measure.inRank

private theorem combine (ps : List (HF.Formula 1))
    (sm : depth (ps.foldr andF collectionF) ≤ 1024) :
    Deriv (collectionF :: ps) (ps.foldr andF collectionF) (4*2^220) (24*ps.length) ∧
    ∀ a ∈ collectionF :: ps, depth a ≤ 2^220 := by
  induction ps with
  | nil =>
    refine ⟨(Deriv.hyp List.mem_cons_self).enlarge (Nat.zero_le _) (Nat.zero_le _),?_⟩
    intro a i
    obtain rfl := List.mem_singleton.mp i
    exact sm.trans (by decide)
  | cons a ps ih =>
    rw [List.foldr_cons] at sm ⊢
    have z := sm
    rw [depth_and] at z
    obtain ⟨t,u⟩ := ih (by omega)
    constructor
    · have p : Deriv (collectionF :: a :: ps) a (4*2^220) 0 :=
        (Deriv.hyp (.tail _ List.mem_cons_self)).enlarge (Nat.zero_le _) le_rfl
      rw [List.length_cons,Nat.mul_succ]
      have q := t.weaken (Θ:=collectionF :: a :: ps) <| by
        intro v i
        rcases List.mem_cons.mp i with rfl | j
        · exact List.mem_cons_self
        exact .tail _ (.tail _ j)
      have c : price (andF a (ps.foldr andF collectionF)) ≤ 4*2^220 := by
        rw [price]; omega
      have v := p.andI q c
      rw [Nat.zero_max] at v
      exact v
    · intro v i
      rcases List.mem_cons.mp i with rfl | j
      · exact u _ List.mem_cons_self
      rcases List.mem_cons.mp j with rfl | j
      · omega
      exact u v (.tail _ j)

private theorem assembleRank (r : Tests Ω)
    (e : Force.extend α (expanded (target (site Ω))) Γ)
    (u : Universe Γ α U W M) :
    Pf Γ (rename α (atHead (rankLaw rankF))) (cost+4560) := by
  have go : Bundle.Ready Γ (targetSite α) (α 13) (fun _ => U)
      (collectionF :: fixedLaws) cost := by
    refine ⟨⟨fun p i => ?_⟩,Measure.Pinned.validAt e, fun _ => pad u.name (by decide)⟩
    rcases List.mem_cons.mp i with rfl | i
    · exact r.collection e u
    unfold fixedLaws at i
    rcases List.mem_cons.mp i with rfl | i
    · exact r.measure e u
    rcases List.mem_cons.mp i with rfl | i
    · exact r.choice e u
    obtain ⟨a,h,rfl⟩ := List.mem_map.mp i
    exact r.pure a h e u
  let Ξ := full (Joint.augment (baseList (site Ω)))
  have siteData := Measure.Pinned.siteAt e (setupSite (collectionInputs (Operation.base Ξ)))
  obtain ⟨der,sz⟩ := combine fixedLaws rankDepth
  have rank : Pf Γ (tr (targetSite α) (α 13) (fun _ => U) rankF) (cost+3840) :=
    go.force der le_rfl sz siteData.order (by decide)
  exact namedRank (Ω:=Ω) (G:=rankF) (rankDepth.trans (by decide)) e
    (pad u.name (by decide)) (pad (r.region e u) (by decide)) rank (by decide)

private theorem headSize {u : HF.Formula 1} (size : depth u ≤ 2^246) : price (atHead u) + 64 ≤ K := by
  have d : depth (atHead u) ≤ 86 + 4 * depth u := by
    rw [atHead,tr]
    exact Line.Ground.depth_bound ..
  unfold price K
  omega

theorem atRankOf (r : Tests Ω) : atRank Ω rankF := by
  have priceOk := headSize (rankLawSize (G:=rankF) (rankDepth.trans (by decide)))
  let Ξ := withCollection (Operation.base (full (Joint.augment (baseList (site Ω)))))
  exact pad (withUniverse (Ω:=Ξ) (d:=cost+4560) priceOk
    (fun e _ _ _ u => assembleRank r e u)) (by decide)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing
end
