import Q5Bounds.Q5.Lower.Frontend.CodeSitePowerShortReach
import Q5Bounds.Q5.Lower.Frontend.CodeSitePowerShortState
/-! Membership of the mixed condition from stage consistency. -/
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

open GraphKit.Orders (carrierF edgeF cutF relationF)
open Prepared.Bearing.HeadSite.PinBuild (readCarrier rawOfMember)
open Prepared.Bearing.HeadSite.Five (cutOrder)
open private LowTag.Cut.readEdge from Q5Bounds.Q5.Lower.Frontend.CodeJointLowCompare
variable {C R κ N X D B T : Fin n}

open QuotientRows (Names cost)
open HeadForcing.Dependent (Link History)
open HeadForcing.Dependent.Transition (GoodAt StepAt)
open HeadForcing.Dependent.Transition.Short (Admits Arc Earlier issue CheckedMoves)
open GraphCollect.Assemble.Gap.Early.Index.DC.First (chainJoin)
open Force (checkAt)
variable {Y : Fin n}

open Prepared.Bearing.HeadSite.Five.Mixing (Stage)
open GraphKit.Orders (stepF regularF inLevelF dep_relation)
open Order.Compose (renRaw renIn)
open private Common.diagonal from Q5Bounds.Q5.Lower.Frontend.CodeSitePowerCommonLift
open private Order.recordFits from Q5Bounds.Q5.Lower.Frontend.CodeOrderCompose
open private Order.spec from Q5Bounds.Q5.Lower.Frontend.CodeSetOrderRead
variable {G E K₀ L F : Fin n}
namespace MixedHistory.Projected

def StepAtAll (Ω : List (HF.Formula 1)) : Prop :=
  ∀ {n} {Γ : List (HF.Formula n)} {α : Fin 19 → Fin n}
    {θ H u β M t y σ C R κ p X D U B T i a s v K₀ L G F E z g},
    State Ω Γ α θ H u β M t y σ C R κ p X D U B T i a s v K₀ L G F E z →
    Stage Γ g (α 11) M → Pf Γ (Order.Compose.raw z) 0 →
    Pf Γ (inLevelF z (α 11)) 0 →
    Pf Γ (stepF g (α 11) z z) (limit+2^242+2^163)

attribute [local irreducible] regularF stepF Order.history Order.Compose.raw

private theorem atRecord (steps : StepAtAll Ω)
    (h : State Ω Γ α θ H u β M t y σ C R κ p X D U B T i a s v K₀ L G F E z)
    (old : Pf Γ (Order.Compose.raw z) 0) (rank : Pf Γ (inLevelF z (α 11)) 0)
    (rec₀ : Hit Γ (Order.record g (α 11) t t) 0) :
    Pf Γ (Force.valid (targetSite α) z) (limit+2^243) := by
  let P := regularF (α 11)
  let Q := Order.Compose.level (α 11) M
  let W := Order.history g (α 11)
  let Δ := W :: Q :: P :: Γ
  have j : Force.extend id Γ Δ := Atoms.EqLogic.keep fun _ h' =>
    .tail _ (.tail _ (.tail _ h'))
  have top : Stage Δ g (α 11) M :=
    ⟨h.query.zone.env.ground.map j,get (.tail _ (.tail _ List.mem_cons_self)),
      get (.tail _ List.mem_cons_self),get List.mem_cons_self⟩
  have st := h.map j
  have step := steps st top (Order.extra W (Order.extra Q (Order.extra P old)))
    (Order.extra W (Order.extra Q (Order.extra P rank)))
  have result := Order.introduce (top.history.andI step (Order.recordFits g (α 11) z z))
  have sz : depth carrierF ≤ 420 := (dep_relation 1 0 0).trans (by decide)
  have get' := (Order.spec st.query.zone.table.carrier z sz).2
  rw [Order.renameCarrier] at get'
  have out := ap get' result
  have a₁ := out.inlineProof (Order.extra Q (Order.extra P rec₀.left.pf))
  have a₂ := a₁.inlineProof (Order.extra P h.query.zone.hi.lev)
  exact pad (a₂.inlineProof h.query.zone.hi.reg) (by decide)

/-- Synchronize the mixed set with a history for the ambient order and
use its diagonal step to read membership in the high carrier. -/
theorem consistentOfSteps (steps : StepAtAll Ω) : Consistent Ω := by
  intro n Γ α θ H u β M t y σ C R κ p X D U B T i a s v K₀ L G F E z h old rank
  have q := Common.diagonal h.query.zone h.query.live
  have j := Union.opening q
  have v' := carry j old
  have r' := carry j rank
  rw [renRaw] at v'
  rw [renIn] at r'
  refine pad (q.elim (p:=Force.valid (targetSite α) z) (e:=limit+2^243)
    ?_ (of_decide_eq_true rfl)) (by decide)
  exact done (atRecord (g:=0) steps (h.map j) v' r' q.opened)

end MixedHistory.Projected

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common
end
