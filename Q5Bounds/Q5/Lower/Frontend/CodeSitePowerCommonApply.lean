import Q5Bounds.Q5.Lower.Frontend.CodeSitePowerCommonDC
import Q5Bounds.Q5.Lower.Frontend.CodeSiteSelectorStageSetup

/-! # The head order and length for the decision history

We use a coordinate strictly above the support bound for u and strictly
below the already fixed regular head θ. This is the same head at which
the resulting refinement is to be lifted back to the full order.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Order.Compose (Hit Goal done bounded)
open Force (Pf K Site get ap pad carry comp edge carryEdge carryValid)
open Atoms.EqLogic (eqAt memAt carryEq carryActive)
open Foundation (carryMem)
open Decide
open Measure.Pinned (targetSite)
open Prepared.Bearing.HeadSite (expanded)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m} {Ω : List (HF.Formula 1)}
  {U W M x y c p j q a l H s t r v u θ β : Fin n} {α : Fin 19 → Fin n}
local notation "op" => VonNeumannArithmetic.ordered

open Order.Compose (small)
open Transversal (assigned assignedMap assignedSize)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private Union.opening from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankUnionStageCutoff
variable {b g z h i σ j' : Fin n}
open Source.Forcing.Realize (goodHead dcOrder allForceDC)
open GraphKit.Orders (carrierF edgeF coordinateF regularF)
open Prepared.Bearing.HeadSite (orderBody atCoordinate)
open private Order.Given Order.Given.mk Order.Given.pf Order.Given.size Order.Given.left
  Order.Given.right Order.Given.split Order.space from Q5Bounds.Q5.Lower.Frontend.CodeOrderRegular
variable {C R κ : Fin n}

open Greatest.Permutation.Mixed (carryLaw)

structure Slice (Γ : List (HF.Formula n)) (θ β σ C R κ : Fin n) : Prop where
  limit : Pf Γ (Head.limitAt θ) 0
  above : Pf Γ (.mem β σ) 0
  below : Pf Γ (.mem σ θ) 0
  coord : Pf Γ (coordinateF σ) 0
  choice : ChoiceAt Γ θ σ C R κ

theorem Slice.map (p : Slice Γ θ β σ C R κ) (k : Force.extend f Γ Δ) :
    Slice Δ (f θ) (f β) (f σ) (f C) (f R) (f κ) := by
  have a := carry k p.limit
  have b := carry k p.coord
  rw [Head.limitAt,Line.rename_comp] at a
  rw [Order.Compose.renCoord] at b
  exact ⟨a,carry k p.above,carry k p.below,b,p.choice.map k⟩

theorem withLength (paid : GroundRules.Ready Γ [Transversal.coordinateRule])
    (reg : Pf Γ (regularF θ) 24) (sm : Pf Γ (.mem β θ) 24) (gh : Pf Γ (good θ) 48)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ σ C R κ, Slice Δ (f θ) (f β) σ C R κ → Pf Δ .bot d) :
    Pf Γ .bot (d+2048) := by
  let L := Head.limitAt θ
  have k := Force.addContext Γ L
  have limit : Pf (L :: Γ) L 0 := get List.mem_cons_self
  have h := Transversal.withCoordinate (paid.map k)
    (Order.extra L (Order.Compose.ordOfReg reg)) limit (Order.extra L sm) (d:=d+1024) (by
      intro m Δ f l σ lo hi co
      refine withOrder (carryGood (comp k l) gh) hi co ?_
      intro o Ξ g j C R κ choice
      have a := carry (comp l j) limit
      have b := carry j co
      unfold L at a
      rw [Head.limitAt,Line.rename_comp] at a
      rw [Order.Compose.renCoord] at b
      exact go (comp k (comp l j)) (g σ) C R κ ⟨a,carry j lo,carry j hi,b,choice⟩)
  exact pad (h.inlineProof (readGood gh).1) (by omega)

theorem DenseIndices.map (a : DenseIndices Γ w u y) (j : Force.extend f Γ Δ) :
    DenseIndices Δ (w.map f) (f u) (f y) := by
  intro o d Ξ g k r vr σ i go
  exact a (comp j k) vr σ i go

/-- The history must return the indexed refinement for the actual
coordinate at which dependent choice was just specialized. -/
def AtLength (Γ : List (HF.Formula n)) (w : Site n) (u H σ t y : Fin n) (d : Nat) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ q z, Pf Δ (edge (w.map f) q (f t)) 512 →
    Result Δ (w.map f) (f u) (f H) (f σ) (f y) q z → Pf Δ .bot d

theorem AtLength.map (a : AtLength Γ w u H σ t y d) (j : Force.extend f Γ Δ) :
    AtLength Δ (w.map f) (f u) (f H) (f σ) (f t) (f y) d := by
  intro o Ξ g k q z qt h
  exact a (comp j k) q z qt h

def RunDC (Ω : List (HF.Formula 1)) : Prop :=
  ∀ {n} {Γ : List (HF.Formula n)} {α : Fin 19 → Fin n},
    Force.extend α (expanded (target (site Ω))) Γ →
    ∀ {θ H u β M t y σ C R κ}, Region Γ (targetSite α) θ H (α 11) M →
    Order.closed n Order.Change.law ∈ Γ → Order.closed n LowTag.law ∈ Γ →
    Slice Γ θ β σ C R κ → Pf Γ (bounded u β) 24 →
    Pf Γ (Force.valid (targetSite α) t) 512 → Pf Γ (Force.named (targetSite α) y) 512 →
    DenseIndices Γ (targetSite α) u y →
    AtLength Γ (targetSite α) u H σ t y (2^248+1) → Pf Γ .bot (2^248+2^246)

theorem indexedReturn (paid : closedAtInput Transversal.coordinateRule.sentence ∈ Ω)
    (run : RunDC Ω) : IndexedReturn Ω := by
  intro n Γ α e θ H u β M t y Z law low sm bd gh vt ly D A
  have k := BoundedName.receipt e paid
  refine pad (withLength k Z.lo.reg sm gh (d:=2^248+2^246) ?_) (by decide)
  intro m Δ f i σ C R κ S
  have b := carry i bd
  rw [Order.Compose.renBounded] at b
  refine run (comp e i) (Z.map i) (carryLaw i law) (DecoderArithmetic.Values.closedMap i low)
    S b (carryValid i vt) (carry i ly) (DenseIndices.map D i) ?_
  intro o Ξ g j q z qt h
  exact A (comp i j) (g σ) q z qt h

theorem atDC (paid : closedAtInput Transversal.coordinateRule.sentence ∈ Ω)
    (run : RunDC Ω) : Predensity Ω := predensity (indexedReturn paid run)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common
end
