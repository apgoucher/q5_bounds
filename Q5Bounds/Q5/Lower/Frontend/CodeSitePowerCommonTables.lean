import Q5Bounds.Q5.Lower.Frontend.CodeSitePowerCommonRows

/-! Actual names for the quotient and its two relations. The first
filter ranges over tagged children of the checked carrier. The other
two range over checked pairs, in the ground domains Q × Q and σ × Q.
All bounds and Separation witnesses are chosen before DC is used. -/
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
namespace QuotientRows
variable {L J E : Fin n} {Q : HF.Formula n}
open HeadForcing.Normal (Space Bounds withBounds withSpace)
variable {A : Args n} {k : Kind} {I : Fin n}

def Args.head (A : Args n) : Site n := ⟨A.C,A.R,A.w.names⟩

def Domain (Γ : List (HF.Formula n)) (A : Args n) (X U : Fin n) : Prop :=
  ∃ J, Space Γ A.head X J ∧ Table Γ (test .member) A.slots J U

def Relation (Γ : List (HF.Formula n)) (A : Args n) (k : Kind) (I U : Fin n) : Prop :=
  ∃ L V J Y, HeadForcing.Normal.Bounds Γ A.head I A.w.carrier L V J Y ∧
    Table Γ (test k) A.slots J U

structure Names (Γ : List (HF.Formula n)) (A : Args n) (X U B T : Fin n) : Prop where
  domain : Domain Γ A X U
  below : Relation Γ A .below A.w.carrier B
  decisions : Relation Γ A .decides A.σ T

theorem Domain.map (a : Domain Γ A X U) (i : Force.extend f Γ Δ) :
    Domain Δ (A.map f) (f X) (f U) := by
  obtain ⟨J,s,t⟩ := a
  exact ⟨f J,Space.map s i,slotsMap f ▸ t.map i⟩

theorem Relation.map (a : Relation Γ A k I U) (i : Force.extend f Γ Δ) :
    Relation Δ (A.map f) k (f I) (f U) := by
  obtain ⟨L,V,J,Y,b,t⟩ := a
  exact ⟨f L,f V,f J,f Y,b.map i,slotsMap f ▸ t.map i⟩

theorem Names.map (a : Names Γ A X U B T) (i : Force.extend f Γ Δ) :
    Names Δ (A.map f) (f X) (f U) (f B) (f T) :=
  ⟨a.domain.map i,a.below.map i,a.decisions.map i⟩

private theorem binary (A : Args n) (k : Kind) (I : Fin n)
    (paid : Receipt Γ) (laws : GroundRules.Ready Γ quotientRules)
    (un : Atoms.Equation.Unions Γ) (reg : (test k).rule ∈ quotientRules)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ U, Relation Δ (A.map f) k (f I) U → Pf Δ .bot d) :
    Pf Γ .bot (max 626 d+680) := by
  have b := paid.basis
  refine pad (withBounds (d:=d+96) A.head I A.w.carrier b.ords.ground.equality
    b.pair un b.power paid.checks ?_) (by omega)
  intro m Δ f i L V J Y bounds
  apply BoundedName.withTable (P:=test k) (laws.map i) reg (A.map f).slots J
  intro o Θ g j U a
  rw [slotsMap] at a
  exact go (comp i j) U ⟨g L,g V,g J,g Y,bounds.map j,a⟩

theorem build (A : Args n) (X : Fin n)
    (paid : Receipt Γ) (laws : GroundRules.Ready Γ quotientRules)
    (un : Atoms.Equation.Unions Γ)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ U B T, Names Δ (A.map f) (f X) U B T → Pf Δ .bot d) :
    Pf Γ .bot (max 626 d+1800) := by
  have b := paid.basis
  refine pad (withSpace (d:=max 626 d+1460) A.head X b.ords.ground.equality
    b.pair un b.power ?_) (by omega)
  intro m Δ f i J space
  refine pad (BoundedName.withTable (P:=test .member) (d:=max 626 d+1360)
    (laws.map i) List.mem_cons_self (A.map f).slots J ?_) (by omega)
  intro o Θ g j U a
  rw [slotsMap] at a
  have ij := comp i j
  have dom : Domain Θ (A.map (g ∘ f)) (g (f X)) U := ⟨g J,Space.map space j,a⟩
  refine pad (binary (d:=max 626 d+680) (A.map (g ∘ f)) .below (g (f A.w.carrier))
    (paid.map ij) (laws.map ij) (un.map ij) (.tail _ List.mem_cons_self) ?_) (by omega)
  intro l Ξ h k B first
  have ijk := comp ij k
  refine binary (d:=d) (A.map (h ∘ g ∘ f)) .decides (h (g (f A.σ)))
    (paid.map ijk) (laws.map ijk) (un.map ijk) (.tail _ (.tail _ List.mem_cons_self)) ?_
  intro r Λ u v T second
  exact go (comp ijk v) (u (h U)) (u B) T ⟨dom.map (comp k v),first.map v,second⟩

end QuotientRows

open QuotientRows (Names)

def ByRows (Ω : List (HF.Formula 1)) : Prop :=
  ∀ {n} {Γ : List (HF.Formula n)} {α : Fin 19 → Fin n}
    {θ H u β M t y σ C R κ p X D U B T},
    Query Ω Γ α θ H u β M t y σ C R κ p X D →
    Names Γ ⟨C,R,θ,targetSite α,u,σ,y⟩ X U B T →
    CheckedMoves Γ ⟨C,R,α 16⟩ p σ X U B T D moveBudget ∧
    Close Γ α C R p κ σ X D U B T u H t y

theorem byTables (fees : ∀ r ∈ quotientRules, closedAtInput r.sentence ∈ Ω)
    (residual : ByRows Ω) : Quotient Ω := by
  intro n Γ α θ H u β M t y σ C R κ p X D a go
  have rules : GroundRules.Ready Γ quotientRules := fun r h =>
    BoundedName.receipt a.scope (fees r h) _ List.mem_cons_self
  refine pad (QuotientRows.build (d:=2^248+2^245+2^244+80000)
    ⟨C,R,θ,targetSite α,u,σ,y⟩ X a.paid rules a.zone.un ?_) (by decide)
  intro m Δ f i U B T names
  obtain ⟨moves,close⟩ := residual (a.map i) names
  exact go i U B T moves close

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common
end

