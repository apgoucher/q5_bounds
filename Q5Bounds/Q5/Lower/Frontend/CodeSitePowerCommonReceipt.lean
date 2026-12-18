import Q5Bounds.Q5.Lower.Frontend.CodeSitePowerCommonStart
import Q5Bounds.Q5.Lower.Frontend.CodeHeadShortIndex
import Q5Bounds.Q5.Lower.Frontend.ForcingCheckLowRules

/-! # Paying for head choice at a live query

The three filter and check registrations and the low check laws
are already present in the common funded theory. Reuse the empty
set given by numeral zero. The membership of the starting value
follows by checking the actual upper carrier and condition.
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

structure Paid (Ω : List (HF.Formula 1)) : Prop where
  checks : HeadForcing.checkLaw ∈ Ω
  normal : closedAtInput HeadForcing.Normal.rows.rule.sentence ∈ Ω
  history : closedAtInput HeadForcing.Dependent.Transition.test.rule.sentence ∈ Ω
  low : ∀ r ∈ CheckLow.rules, closedAtInput r.sentence ∈ Ω

structure Receipt (Γ : List (HF.Formula n)) : Prop where
  checks : Checks Γ
  rules : GroundRules.Ready Γ [HeadForcing.Normal.rows.rule,HeadForcing.Dependent.Transition.test.rule]
  basis : CheckLow.Basis Γ
  zero : Pf Γ (ex (empty 0)) 512

theorem Receipt.map (r : Receipt Γ) (i : Force.extend f Γ Δ) : Receipt Δ :=
  ⟨r.checks.map i,r.rules.map i,r.basis.map i,carry i r.zero⟩

theorem receipt (paid : Paid Ω) (e : Force.extend α (expanded (target (site Ω))) Γ) :
    Receipt Γ := by
  let Λ := Prepared.Bearing.HeadSite.Five.initial (site Ω)
  have c := (Order.Compose.Joint.Ordinals.headClosed (setupTheory Λ)).map e
  have seed : closedAtInput NumberSetup.seed ∈ setupTheory Λ :=
    inductionKept (.tail _ (numberSeed _))
  have zero : Pf Γ (ex (empty 0)) 512 := NumberCases.obtainZero (get (c _ seed))
  refine ⟨HeadForcing.atSite e paid.checks,?_,CheckLow.basis ?_,zero⟩
  · intro r h
    rcases List.mem_cons.mp h with rfl|h
    · exact BoundedName.receipt e paid.normal _ List.mem_cons_self
    · exact BoundedName.receipt e paid.history _ h
  · intro r h
    exact BoundedName.receipt e (paid.low r h) _ List.mem_cons_self

theorem Start.member (s : Start Γ w θ H t p C X D) (r : Receipt Γ)
    (A : Foundation.Data Γ ⟨C,R,N⟩) (v : Pf Γ (Force.valid w t) 512) :
    Pf Γ (memAt ⟨C,R,N⟩ p D X) (2^245) := by
  have h := HeadForcing.putCheck (w:=⟨C,R,N⟩) (p:=p) r.basis.ords.ground.equality
    r.basis.pair r.zero r.basis.unique s.space v s.point
  exact pad (childMember A s.low h) (by decide)

/-- The actual transition table and complete history at a refinement.
The consuming proof may use the table law at subsequent refinements. -/
def Return (Γ : List (HF.Formula n)) (w : Site n) (p κ X U B T D : Fin n)
    (d : Nat) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ q bound r y, Pf Δ (Force.valid (w.map f) q) 0 → Pf Δ (edge (w.map f) q (f p)) 0 →
      Table Δ transition (params (w.map f) (f κ) (f X) (f U) (f B) (f T) (f D)) bound r →
      Pf Δ (Run (w.map f) q (f κ) (f X) r y) 0 → Pf Δ .bot d

theorem Return.map (h : Return Γ w p κ X U B T D d) (k : Force.extend f Γ Δ) :
    Return Δ (w.map f) (f p) (f κ) (f X) (f U) (f B) (f T) (f D) d := by
  intro o Ξ g j q a r y v l t u
  exact h (comp k j) q a r y v l t u

abbrev moveBudget := 2^248 - 2^244
abbrev returnBudget := 2^248 + 2^245

theorem Start.history (s : Start Γ w θ H t p C X D)
    (z : Region Γ w θ H b M) (a : Slice Γ θ β σ C R κ) (r : Receipt Γ)
    (O : Force.Preorder Γ ⟨C,R,N⟩) (A : Foundation.Data Γ ⟨C,R,N⟩)
    (v : Pf Γ (Force.valid w t) 512) (ord : Pf Γ (ordinalFormula σ) 24)
    (moves : CheckedMoves Γ ⟨C,R,N⟩ p σ X U B T D moveBudget)
    (go : Return Γ ⟨C,R,N⟩ p κ X U B T D returnBudget) :
    Pf Γ .bot (2^248+2^245+2^244+80000) := by
  have v₀ : Pf Γ (Force.valid ⟨C,R,N⟩ p) 512 := s.low
  have E := z.env.ground.equality
  have first := s.member r A v
  have dc := atHead (κ:=κ) (w:=⟨C,R,N⟩) a.choice.law v₀
  have ci := pad a.choice.input (by decide : 24 ≤ 512)
  have cy := pad s.space (by decide : 0 ≤ 512)
  have l : HeadForcing.Dependent.Transition.GoodMoves Γ ⟨C,R,N⟩ p κ X U B T D
      (max moveBudget (2^246)+1) := moves.good A O E v₀ ci
  exact pad (HeadForcing.Dependent.Transition.LocalMoves.runTight (k:=returnBudget)
    (l.total A O v₀ first) r.rules List.mem_cons_self
    (.tail _ List.mem_cons_self) E O A z.pair z.un r.basis.power r.zero r.checks
    r.basis.unique v₀ ord ci cy dc first go) (by decide)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common
end
