import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureRegionImages
import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureTestRange
import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureTestZero
import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureMovesRows

/-! # What the fixed trace must prove after the two selections

The only extra name needed for the range and order-type deductions is
the restriction j of J to λ. The same restriction is used for both.
Of the thirteen tests, enumeration and coverage follow from this range,
the domain hit uses the image equation at refinements, and reflection
uses the empty row. The remaining nine formulas and the transfer
conjunct of regression are listed without the derived tests.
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
open Superhuge (uncountableCardinal subset bijective)
open Two (domain)
open Q5Bounds.Theory (transitiveFormula)

def other : List (HF.Formula 7) :=
  [fiber 4 5 6 2, Measure.Seed.Support.test 1 3 4 5 6, uncountableCardinal 2, down 0, first 1 2, next 1 2,
    slice .meet 4 5 6 2, slice .complement 4 5 6 2, slice .cone 4 5 6 2]

theorem otherCount : other.length = 9 := by rfl

structure Tests (Γ : List (HF.Formula n)) (α : Fin 19 → Fin n)
    (ρ : Fin 7 → Fin n) (j : Fin n) : Prop where
  bij : Pf Γ (tr (targetSite α) (α 13) (three j (ρ 2) (ρ 6)) (bijective 0 1 2)) (320*T)
  sub : Pf Γ (tr (targetSite α) (α 13) (two j (ρ 5)) (subset 0 1)) (320*T)
  ord : Pf Γ (tr (targetSite α) (α 13) (fun _ => j) (preserves (0 : Fin 1))) (320*T)
  fn : Pf Γ (tr (targetSite α) (α 13) (fun _ => ρ 5) (functional (0 : Fin 1))) (320*T)
  zero : ZeroRows Γ α (ρ 5)
  images : DenseImages Γ (targetSite α) (α 13) ρ
  reg : Pf Γ (tr (targetSite α) (α 13) ρ (transferRegression 4 5 6 2)) (320*T+11360)
  others : Bundle Γ (targetSite α) (α 13) ρ other (320*T+11840)

theorem Tests.map (a : Tests Γ α ρ j) (i : Force.extend f Γ Δ) :
    Tests Δ (f ∘ α) (f ∘ ρ) (f j) := by
  have b := Force.carryTr i a.bij
  have s := Force.carryTr i a.sub
  rw [SetArithmetic.three_map] at b
  rw [SetArithmetic.two_map] at s
  exact ⟨b,s,Force.carryTr i a.ord,Force.carryTr i a.fn,fun h => a.zero (comp i h),
    fun h => a.images (comp i h),Force.carryTr i a.reg,a.others.map i⟩

private theorem separate (q : HF.Formula 7) (h : q ∈ afterHeight) :
    q = regression 4 5 6 2 ∨ q = hit 5 6 4 ∨ q = reflects 4 5 6 ∨
      q = enumerates 5 6 2 ∨ q ∈ other := by
  simp only [afterHeight,Measure.Seed.normalTests,other,List.mem_append,List.mem_cons,
    List.not_mem_nil,or_false] at h ⊢
  tauto

theorem Tests.bundle (a : Tests Γ α ρ j) (c : Frame ps Γ α W M L H t ρ j) :
    Bundle Γ (targetSite α) (α 13) ρ afterHeight (320*T+11840) := by
  have laws : Force.Laws Γ (targetSite α) := (Listing.basis c.head.origin).order
  have live := pad c.restriction (show 512 ≤ T by decide)
  obtain ⟨enum,cover⟩ := range laws c.ready.live c.ready.names live a.bij a.sub (by decide)
  refine ⟨fun q h => ?_⟩
  rcases separate q h with rfl | rfl | rfl | rfl | m
  · exact graphRegression laws c.ready.live c.ready.names cover a.reg
  · exact c.domainHitAt a.images
  · exact reflectsAt c.head.origin c.head.un c.ready.names a.fn a.zero
  · exact pad enum (by decide)
  exact a.others.lookup q m

/-- The graph allocator fixes three names before the two selections.
Its proof of the tests can use all the equations of those selections
and any retained ground data about the three names. -/
def Trace (ps : List (HF.Formula 5)) : Prop :=
  ∀ {n} {Γ : List (HF.Formula n)} {α : Fin 19 → Fin n} {W M L H t B k},
    Head ps Γ α W M L H t B k →
    (∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ J s j, Pf Δ (named (targetSite (f ∘ α)) J) (320*T) →
      Pf Δ (named (targetSite (f ∘ α)) s) (320*T) →
      Pf Δ (named (targetSite (f ∘ α)) j) (320*T) →
      (∀ {l} {Ξ : List (HF.Formula l)} {g : Fin m → Fin l}, Force.extend g Δ Ξ →
        ∀ Z D, Frame ps Ξ (g ∘ f ∘ α) (g (f W)) (g (f M)) (g (f L)) (g (f H))
          (g ∘ f ∘ t) (assign (g ∘ slots (f B) (f k) (f (t 0)) J s) Z D) (g j) →
        Tests Ξ (g ∘ f ∘ α) (assign (g ∘ slots (f B) (f k) (f (t 0)) J s) Z D) (g j)) →
      Pf Δ .bot (320*T+12010)) → Pf Γ .bot (320*T+2^241)

/-- This test only concerns the two checked arguments. -/
def Moves (ps : List (HF.Formula 5)) : Prop :=
  ∀ {n} {Γ : List (HF.Formula n)} {α : Fin 19 → Fin n} {W M L H t B k},
    Head ps Γ α W M L H t B k →
    ∀ l, Checked.Card.FirstCheck Γ α l → Pf Γ (named (targetSite α) l) 512 →
    Pf Γ (tr (targetSite α) (α 13) (slots B k l B B) (Checked.moves 1 2)) (318*T)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
end
