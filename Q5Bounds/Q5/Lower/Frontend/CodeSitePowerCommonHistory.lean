import Q5Bounds.Q5.Lower.Frontend.CodeSitePowerCommonReceipt

/-! # The remaining quotient names and the two history lemmas

The start condition, both ambient orders, the check names and the
length are fixed first. The quotient can then be supplied by three
names, a step on correct prefixes at checked indices, and closure at
the full length. The same three names are used on both sides of DC.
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
open Order.Compose (renReg ordOfReg)
open GraphKit.Orders (cutF relationF)
open Prepared.Bearing.HeadSite.PinBuild (readCarrier diagonalCut)
open Force (checkAt)
open HeadForcing (Checks withCheck)
open Hierarchy.FirstHead
open Greatest.Permutation.Mixed (carryLaw)
variable {N X D : Fin n}
open HeadForcing.Dependent (Run atHead)
open HeadForcing.Dependent.Transition (params)
open HeadForcing.Dependent.Transition.Short (CheckedMoves)
open BoundedName (Table)
open Q5Bounds.Theory (ordinalFormula)
local notation "transition" => HeadForcing.Dependent.Transition.test
variable {B T : Fin n}

structure Query (Ω : List (HF.Formula 1)) (Γ : List (HF.Formula n)) (α : Fin 19 → Fin n)
    (θ H u β M t y σ C R κ p X D : Fin n) : Prop where
  scope : Force.extend α (expanded (target (site Ω))) Γ
  zone : Region Γ (targetSite α) θ H (α 11) M
  law : Order.closed n Order.Change.law ∈ Γ
  low : Order.closed n LowTag.law ∈ Γ
  slice : Slice Γ θ β σ C R κ
  size : Pf Γ (bounded u β) 24
  live : Pf Γ (Force.valid (targetSite α) t) 512
  name : Pf Γ (Force.named (targetSite α) y) 512
  dense : DenseIndices Γ (targetSite α) u y
  start : Start Γ (targetSite α) θ H t p C X D
  paid : Receipt Γ
  ordinal : Pf Γ (ordinalFormula σ) 24
  order : Force.Preorder Γ ⟨C,R,α 16⟩
  data : Foundation.Data Γ ⟨C,R,α 16⟩

theorem Query.map (a : Query Ω Γ α θ H u β M t y σ C R κ p X D)
    (i : Force.extend f Γ Δ) : Query Ω Δ (f ∘ α) (f θ) (f H) (f u) (f β) (f M)
    (f t) (f y) (f σ) (f C) (f R) (f κ) (f p) (f X) (f D) := by
  have b := carry i a.size
  rw [Order.Compose.renBounded] at b
  exact ⟨comp a.scope i,a.zone.map i,carryLaw i a.law,DecoderArithmetic.Values.closedMap i a.low,
    a.slice.map i,b,carryValid i a.live,carry i a.name,DenseIndices.map a.dense i,
    a.start.map i,a.paid.map i,by
      have o := carry i a.ordinal
      rw [Order.Compose.renOrd] at o
      exact o,a.order.map i,a.data.map i⟩

/-- Full-length closure may consume the indexed answer continuation
only after the solution and its transition table have been supplied. -/
def Close (Γ : List (HF.Formula n)) (α : Fin 19 → Fin n)
    (C R p κ σ X D U B T u H t y : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ q bound r z, Pf Δ (.mem q (f C)) 0 → Pf Δ (entry (f R) q (f p)) 0 →
      Table Δ transition
        (params ⟨f C,f R,f (α 16)⟩ (f κ) (f X) (f U) (f B) (f T) (f D)) bound r →
      Pf Δ (Run ⟨f C,f R,f (α 16)⟩ q (f κ) (f X) r z) 0 →
      AtLength Δ (targetSite (f ∘ α)) (f u) (f H) (f σ) (f t) (f y) (2^248+1) →
      Pf Δ .bot returnBudget

def Quotient (Ω : List (HF.Formula 1)) : Prop :=
  ∀ {n} {Γ : List (HF.Formula n)} {α : Fin 19 → Fin n}
    {θ H u β M t y σ C R κ p X D}, Query Ω Γ α θ H u β M t y σ C R κ p X D →
    (∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ U B T, CheckedMoves Δ ⟨f C,f R,f (α 16)⟩ (f p) (f σ) (f X) U B T (f D) moveBudget →
      Close Δ (f ∘ α) (f C) (f R) (f p) (f κ) (f σ) (f X) (f D) U B T
        (f u) (f H) (f t) (f y) → Pf Δ .bot (2^248+2^245+2^244+80000)) →
    Pf Γ .bot (2^248+2^245+2^244+2^243)

theorem Query.solve (a : Query Ω Γ α θ H u β M t y σ C R κ p X D)
    (supply : Quotient Ω) (answer : AtLength Γ (targetSite α) u H σ t y (2^248+1)) :
    Pf Γ .bot (2^248+2^245+2^244+2^243) := by
  apply supply a
  intro m Δ f i U B T mvs close
  have v := a.map i
  refine v.start.history v.zone v.slice v.paid v.order v.data v.live v.ordinal mvs ?_
  intro o Ξ g j q bound r z live tag table run
  exact close j q bound r z live tag table run (AtLength.map answer (comp i j))

theorem runDC (paid : Paid Ω) (supply : Quotient Ω) : RunDC Ω := by
  intro n Γ α e θ H u β M t y σ C R κ Z law low S bd vt ly dense answer
  have r := receipt paid e
  let l := 2^248+2^245+2^244+2^243
  refine pad (withStart (d:=l+120) Z S low r.checks vt ?_) (by unfold l; decide)
  intro m Δ f i p X D start
  refine pad (withLaws (d:=l+48) (comp e i) (S.map i) (f (α 16)) ?_) (by unfold l; decide)
  intro Ξ j O A
  have k := comp i j
  let P := ordinalFormula (f σ)
  have g := Force.addContext Ξ P
  have z := comp k g
  have b := carry z bd
  rw [Order.Compose.renBounded] at b
  have a : Query Ω (P :: Ξ) (f ∘ α) (f θ) (f H) (f u) (f β) (f M)
      (f t) (f y) (f σ) (f C) (f R) (f κ) p X D :=
    ⟨comp e z,Z.map z,carryLaw z law,DecoderArithmetic.Values.closedMap z low,
      S.map z,b,carryValid z vt,carry z ly,DenseIndices.map dense z,start.map (comp j g),
      r.map z,get List.mem_cons_self,O.map g,A.map g⟩
  have ord := ordOfReg (Order.Compose.regularAt (S.map k).coord)
  exact pad ((a.solve supply (AtLength.map answer z)).inlineProof ord) (by unfold l; omega)

theorem ofQuotient (paid : Paid Ω) (coordinate : closedAtInput Transversal.coordinateRule.sentence ∈ Ω)
    (supply : Quotient Ω) : Predensity Ω := atDC coordinate (runDC paid supply)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common
end
