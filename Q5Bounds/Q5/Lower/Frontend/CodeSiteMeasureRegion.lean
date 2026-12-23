import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureCompareFixed
import Q5Bounds.Q5.Lower.Frontend.ForcingMeasureRankAtLevels
import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureRegionCovers

/-! # Selecting the domain and measure at the first two power levels

The covering deductions concern the pin used in the ordinal calculation.
Cut the two proofs of liveness into the context once to apply the existing
selection lemmas. After both selections the ordinal cut and lower-rank
proofs use the original slots, as in rankAtHeight.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two)
open GraphKit (depth)
open Measure.Pinned (targetSite validAt)
open Prepared.Bearing.HeadSite (expanded)
open Force (Pf T pad checkAt named tr Bundle)
open Measure.Seed (defines)
open Measure.Seed.Support.Pick
open Superhuge (uncountableCardinal)
open Two (domain)
open Q5Bounds.Theory (transitiveFormula)
open private Force.trRename from Q5Bounds.Q5.Lower.Frontend.CodeSetForceProof
open private Line.Ground.depth_bound from Q5Bounds.Q5.Lower.Frontend.CodeLineGround
open private Measure.Seed.Support.Pick.separate
  from Q5Bounds.Q5.Lower.Frontend.ForcingMeasureRankAtHeight
open private basis from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankDown
open private setupLaws from Q5Bounds.Q5.Lower.Frontend.CodeSetupFacts
open private atomicAt from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankTrans
variable {n : Nat} {Γ : List (HF.Formula n)} {ps : List (HF.Formula 5)}
    {α : Fin 19 → Fin n} {L W M X Y : Fin n} {ρ : Fin 7 → Fin n} {t : Fin 6 → Fin n}

attribute [local irreducible] Force.tr Force.checkAt

/-- All six names are members of the upper listing at the original
condition. In particular, the first one is the check of λ. -/
theorem Upper.Chain.memberAt {H : Fin n} (chain : Upper.Chain Γ α L t)
    (e : Force.extend α (expanded (target (site (Funded.inputs ps)))) Γ)
    (high : Universe Γ (Upper.index α L) H W M) (j : Fin 6) :
    Pf Γ (tr (targetSite α) (α 13) (two H (t j)) (.mem 1 0)) (320*T) := by
  let Λ := Prepared.Bearing.HeadSite.Five.initial (site (Funded.inputs ps))
  have k := (setupLaws Λ).map (Force.comp (Select.headExtension (setupTheory Λ)) e)
  have active := (chain.inside j).activate high.data high.law k.pair
    (Decide.NumberCases.obtainZero k.nums.seed) (α 13)
  let V := Force.valid (targetSite α) (α 13)
  have i := Force.addContext Γ V
  have v : Pf (V::Γ) V 512 := Force.get List.mem_cons_self
  have mem := Decide.childMember ((basis e).map i) v (Order.extra V active)
  rw [atomicAt]
  exact pad (mem.inlineProof (validAt e)) (by decide)

private theorem selectLevels (e : Force.extend α (expanded (target (site (Funded.inputs ps)))) Γ)
    (lx : Pf Γ (named (targetSite α) X) (2^243))
    (ly : Pf Γ (named (targetSite α) Y) (2^243))
    (names : ∀ j, Pf Γ (named (targetSite α) (ρ j)) 512)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
      Force.extend f Γ Δ → ∀ M D,
      (∀ j, Pf Δ (named (targetSite (f ∘ α)) (assign (f ∘ ρ) M D j)) T) →
      Selections Δ (targetSite (f ∘ α)) (assign (f ∘ ρ) M D) (f X) (f Y) →
      Pf Δ (tr (targetSite (f ∘ α)) (f (α 13)) (fun _ => f (ρ 0)) Measure.inRank)
        (320*T+11897)) :
    Pf Γ (tr (targetSite α) (α 13) (fun _ => ρ 0) Measure.inRank) (320*T+12000) := by
  let Q := tr (targetSite α) (α 13) (fun _ => ρ 0) Measure.inRank
  have depthQ : depth Q ≤ 86 + 4 * depth Measure.inRank := by
    unfold Q tr
    exact Line.Ground.depth_bound ..
  have bound := Measure.rankDepth
  have room : price Q + 64 ≤ Force.K := by unfold price Force.K; omega
  let A := named (targetSite α) X
  let B := named (targetSite α) Y
  let i := Force.comp (Force.addContext Γ A) (Force.addContext (A::Γ) B)
  have ei := Force.comp e i
  have p : Pf (B::A::Γ) Q (320*T+11993) := by
    refine pad (withSelections (ρ:=ρ) (α:=α) (L:=X) (R:=Y) (d:=320*T+11897)
      (seedOrders [] (endowed (Funded.inputs ps))) Funded.measureFilters ei
      (Force.get (.tail _ List.mem_cons_self)) (Force.get List.mem_cons_self)
      (Force.carry i (names 1)) (Force.carry i (names 2))
      (Force.carry i (names 5)) (Force.carry i (names 6)) room ?_) (by decide)
    intro m Δ f j Z D lZ lD sel
    have k := Force.comp i j
    have slots : ∀ r, Pf Δ (named (targetSite (f ∘ α)) (assign (f ∘ ρ) Z D r)) T := by
      intro r
      apply pad (d:=512) _ (by decide)
      exact Fin.cases (motive:=fun r =>
        Pf Δ (named (targetSite (f ∘ α)) (assign (f ∘ ρ) Z D r)) 512)
        (Force.carry k (names 0)) (Fin.cases (Force.carry k (names 1))
        (Fin.cases (Force.carry k (names 2)) (Fin.cases lZ (Fin.cases lD
        (Fin.cases (Force.carry k (names 5)) (Fin.cases (Force.carry k (names 6))
          (fun r => r.elim0))))))) r
    have r := go k Z D slots sel
    unfold Q
    rw [tr,Line.Ground.renameTranslate]
    rw [tr] at r
    exact r
  apply (lx.cut ((Order.extra A ly).cut p)).enlarge _ (by decide)
  simp only [price,Force.named,depth,Force.K]
  omega

/-- Use the exact power chain of the AfterPowers context. The original
check of λ occupies slot 2 of the seven-name assignment. -/
theorem atPowers (e : Force.extend α (expanded (target (site (Funded.inputs ps)))) Γ)
    (un : Universe Γ α (ρ 0) W M)
    (chain : Upper.Chain Γ α L t) (slot : t 0 = ρ 2)
    (names : ∀ j, Pf Γ (named (targetSite α) (ρ j)) 512)
    (ck : Pf Γ (checkAt (ρ 1) (α 6)) 512)
    (cl : Pf Γ (checkAt (ρ 2) (α 8)) (318*T))
    (card : Pf Γ (tr (targetSite α) (α 13) ρ (uncountableCardinal 1)) (319*T))
    (fixed : Checked.Transfer Γ α (ρ 1) (ρ 2))
    (branch : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
      Force.extend f Γ Δ → ∀ M D,
      Selections Δ (targetSite (f ∘ α)) (assign (f ∘ ρ) M D) (f (t 1)) (f (t 2)) →
      Bundle.Ready Δ (targetSite (f ∘ α)) (f (α 13)) (assign (f ∘ ρ) M D)
        [domain 4 1 2, defines 3 4 5 6] (320*T+11840) →
      Bundle Δ (targetSite (f ∘ α)) (f (α 13)) (assign (f ∘ ρ) M D) afterHeight (320*T+11840)) :
    Pf Γ (tr (targetSite α) (α 13) (fun _ => ρ 0) Measure.inRank) (320*T+12000) := by
  obtain ⟨one,twoLevels⟩ := chain.covering e
  rw [slot] at one twoLevels
  obtain ⟨lower,height⟩ := Checked.ordinalsAt (ρ:=ρ) e Funded.checkLowPaid
    Funded.comparisonPaid un names ck cl card fixed
  let Ξ := full (Joint.augment (baseList (site (Funded.inputs ps))))
  have col := collectionInputs (Operation.base Ξ)
  refine selectLevels (ρ:=ρ) e (chain.inside 1).live (chain.inside 2).live names ?_
  intro m Δ f ext Z D live sel
  let σ := assign (f ∘ ρ) Z D
  have lo := Force.carryTr ext one
  have hi := Force.carryTr ext twoLevels
  rw [SetArithmetic.two_map] at lo hi
  refine rankAfterSelections (h:=320*T+5760) (ρ:=σ)
    (Force.comp e ext) col sel (Force.carryValid ext (validAt e)) live
    (pad (Decide.carryCheck ext ck) (by decide)) (pad (Decide.carryCheck ext cl) (by decide))
    (pad lo (by decide)) (pad hi (by decide)) (by decide) ?_
  intro ready
  have trans : Pf Δ (tr (targetSite (f ∘ α)) (f (α 13)) σ (transitiveFormula 0)) (320*T) := by
    have y := Force.carryTr ext lower
    rw [show transitiveFormula (0 : Fin 7) =
      rename (two 0 1) (transitiveFormula 0) from rfl, Force.trRename,SetArithmetic.two_map] at y ⊢
    exact y
  have o : Pf Δ (tr (targetSite (f ∘ α)) (f (α 13)) σ (ordinals 0 1)) (320*T) := by
    have y := Force.carryTr ext height
    rw [show ordinals (0 : Fin 7) 1 =
      rename (two 0 1) (ordinals 0 1) from rfl, Force.trRename,SetArithmetic.two_map] at y ⊢
    exact y
  have c : Pf Δ (tr (targetSite (f ∘ α)) (f (α 13)) σ (uncountableCardinal 1)) (320*T) := by
    have y := Force.carryTr ext card
    rw [show uncountableCardinal (1 : Fin 7) =
      rename (two 0 1) (uncountableCardinal 1) from rfl, Force.trRename,SetArithmetic.two_map] at y ⊢
    exact pad y (by decide)
  obtain ⟨cutoff,low⟩ := ordinalCuts ((basis e).map ext).order
    ready.live ready.names trans o c (by decide)
  refine ⟨fun q z => ?_⟩
  rcases Measure.Seed.Support.Pick.separate q z with rfl | rfl | rfl | hz
  · exact pad cutoff (by decide)
  · exact pad low (by decide)
  · exact pad c (by decide)
  exact (branch ext Z D sel ready).lookup q hz

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing
end
