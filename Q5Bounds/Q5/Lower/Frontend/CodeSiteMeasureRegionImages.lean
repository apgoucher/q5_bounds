import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureRegionFrame
import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureResidueHit

/-! # Images of the selected domain and the checked ordinal

The domain is selected after the graph. Its image need only be available
densely. At a condition denying a hit, refine to the image witnesses,
transport the order type of the fixed seed there, and apply the transferred
domain equation. The resulting hit contradicts the original denial.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open GraphKit (depth)
open Measure.Pinned (targetSite validAt)
open Prepared.Bearing.HeadSite (expanded)
open Force (Pf T get pad comp carry checkAt named tr Bundle)
open private Listing.basis from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankDown
open private Force.trRename from Q5Bounds.Q5.Lower.Frontend.CodeSetForceProof

variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {ps : List (HF.Formula 5)} {f : Fin n → Fin m} {α : Fin 19 → Fin n}
  {B W M L H k z J s j : Fin n} {t : Fin 6 → Fin n} {ρ : Fin 7 → Fin n}

attribute [local irreducible] Force.tr Force.checkAt

open Measure (down cut low first next)
open Measure.Seed (defines hit reflects enumerates regression transferRegression fiber slice)
open Measure.Seed.Support (test)
open Measure.Seed.Support.Pick (Selections assign afterHeight ordinals ordinalCuts)
open Superhuge (domain uncountableCardinal subset bijective)
open Q5Bounds.Theory (transitiveFormula)
open Measure.Seed.Support.Pick (domainAt measureAt coverDomain)
open Force (carryValid carryTr carryEdge)
open Superhuge (orderType)
open private Union.botAt from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankUnionIntro

/-- Recover the unpadded selection equations, leaving room for subsequent transport. -/
theorem Frame.domainLaw (a : Frame ps Γ α W M L H t ρ j) :
    Pf Γ (tr (targetSite α) (α 13) ρ (domain 4 1 2)) (51*T+3680) :=
  domainAt (Listing.basis a.head.origin).order a.ready.live a.ready.names a.sel.left a.sel.dom
    a.powers.1 (by decide)

theorem Frame.domainCover (a : Frame ps Γ α W M L H t ρ j) :
    Pf Γ (tr (targetSite α) (α 13) (two (t 2) (ρ 4)) Measure.Seed.Support.Pick.covers)
      (51*T+4960) :=
  coverDomain (Listing.basis a.head.origin).order a.ready.live a.ready.names a.sel.right a.domainLaw
    (pad a.powers.2 (by decide)) (by decide)

theorem Frame.measureLaw (a : Frame ps Γ α W M L H t ρ j) :
    Pf Γ (tr (targetSite α) (α 13) ρ (defines 3 4 5 6)) (51*T+7360) :=
  measureAt (Listing.basis a.head.origin).order a.ready.live a.ready.names a.sel.right a.sel.measure
    a.domainCover (by decide)

structure Images (Γ : List (HF.Formula n)) (w : Force.Site n) (p : Fin n)
    (ρ : Fin 7 → Fin n) (D' L' : Fin n) : Prop where
  liveD : Pf Γ (named w D') T
  liveL : Pf Γ (named w L') T
  image : Pf Γ (tr w p (three (ρ 5) (ρ 4) D') (entry 0 1 2)) (320*T+9000)
  law : Pf Γ (tr w p (three D' (ρ 2) L') (receives 0 1 2)) (320*T+9000)
  sub : Pf Γ (tr w p (two (ρ 6) L') (subset 0 1)) (320*T+9000)

/-- Only the particular domain chosen by the first selection is tested.
The two image names and their common refinement can be local witnesses. -/
def DenseImages (Γ : List (HF.Formula n)) (w : Force.Site n)
    (p : Fin n) (ρ : Fin 7 → Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ q, Pf Δ (Force.valid (w.map f) q) 512 → Pf Δ (Force.edge (w.map f) q (f p)) 512 →
    (∀ {l} {Ξ : List (HF.Formula l)} {g : Fin m → Fin l}, Force.extend g Δ Ξ →
      ∀ r D' L', Pf Ξ (Force.valid ((w.map f).map g) r) T →
      Pf Ξ (Force.edge ((w.map f).map g) r (g q)) T →
      Images Ξ ((w.map f).map g) r (g ∘ f ∘ ρ) D' L' → Pf Ξ .bot (320*T+11005)) →
    Pf Δ .bot (320*T+11830)

theorem Frame.domainHitAt (a : Frame ps Γ α W M L H t ρ j)
    (images : DenseImages Γ (targetSite α) (α 13) ρ)
    (otp : Pf Γ (tr (targetSite α) (α 13) (two (ρ 6) (ρ 2)) (orderType 0 1)) (320*T+720)) :
    Pf Γ (tr (targetSite α) (α 13) ρ (hit 5 6 4)) (320*T+11840) := by
  let P := HF.Formula.all ((andF (entry (6 : Fin 8) 5 0) (.mem 7 0)).imp .bot)
  change Pf Γ (tr _ _ ρ (P.imp .bot)) _
  refine Decide.belowI (a:=P) (b:=.bot) (d:=320*T+11830) (by unfold P; decide +kernel) ?_
  intro m Δ f i q vq qp no
  rw [Union.botAt]
  refine images i q vq qp ?_
  intro l Ξ g b r D' L' vr rq data
  have u := comp i b
  have A := (Listing.basis a.head.origin).map u
  have v := carryValid u a.ready.live
  have qr := pad (carryValid b vq) (show 512 ≤ T by decide)
  have rp := Force.join A.order v qr vr rq (pad (carryEdge b qp) (by decide))
  have ord := carryTr u otp
  rw [SetArithmetic.two_map] at ord
  have ot := Force.down A.order (by decide +kernel) v vr rp ord
  have nt := (a.ready.map u).names
  have yes := Inclusion.domainHit (ρ:=g ∘ f ∘ ρ) A.order vr nt data.liveD data.liveL
    data.image data.law data.sub (pad ot (by decide +kernel)) (by decide)
  have denial := Force.down A.order (by unfold P; decide +kernel) qr vr
    (pad rq (by decide)) (carryTr b no)
  have self := Force.self A.order vr
  have fail := Force.mp (a:=P) (b:=.bot) (e:=320*T+11000) (by unfold P; decide +kernel)
    yes (pad vr (by decide)) (pad self (by decide)) (pad denial (by unfold P; decide +kernel))
  rw [Union.botAt] at fail
  exact fail

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
end
