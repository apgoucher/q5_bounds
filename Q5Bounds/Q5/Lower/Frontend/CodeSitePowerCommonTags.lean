import Q5Bounds.Q5.Lower.Frontend.CodeSitePowerCommonTables
import Q5Bounds.Q5.Lower.Frontend.CodeHeadShortTag

/-! The actual arc and decision tests as formulas in a ground row. -/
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
variable {A : Args n} {k : Kind} {I : Fin n}
open GraphCollect.Assemble.Gap.Early.Index.DC.First
open HeadForcing.Dependent (Link)
open HeadForcing.Dependent.Transition (link)
open HeadForcing.Dependent.Transition.Short (Admits Arc)
open HeadForcing.Dependent.Transition.Short.Inject (checkPairTight)
open Atoms.Equation (openOne)
attribute [local irreducible] Q5Bounds.Choice.SetForcing.Atomic.translate checkAt

theorem payloadSize (k : Kind) (A : Args n) (p z : Fin n) :
    depth (payload k A p z) ≤ 430 := by
  let src : Args 11 := ⟨2,3,4,⟨5,6,7⟩,8,9,10⟩
  let j : Fin 11 → Fin n := Fin.cases p (Fin.cases z A.slots)
  have h := depth_rename j (payload k src 0 1)
  rw [payloadMap] at h
  exact h.le.trans (by cases k <;> decide +kernel)

private theorem toActive (hx : Pf Γ (Force.valid A.w x) 512)
    (u : Admits Γ A.head A.θ p x d) : Goal Γ (activeAt A p x) (max d 512+84) := by
  obtain ⟨v,cut,m,e⟩ := u
  have f : Goal Γ (feeds A p x) (max d 512+60) := by
    unfold feeds
    refine Goal.witness (d:=max d 512+48) v ?_
    simp only [Line.rename_and,Order.Compose.renCut]
    exact ((done cut).leftRight ((done m).leftRight (done e))).raise (by omega)
  unfold activeAt
  exact ((done hx).leftRight f).raise (by omega)

theorem activePayload (hx : Pf Γ (Force.valid A.w x) 512)
    (u : Admits Γ A.head A.θ p x d) :
    Pf Γ (payload .member A p x) (max d 512+84) :=
  toActive hx u (payloadSize .member A p x)

private theorem belowMap (f : Fin n → Fin m) :
    rename f (belowAt A p z i x) = belowAt (A.map f) (f p) (f z) (f i) (f x) := by
  simp only [belowAt,Line.rename_and,activeAt,feedsMap,coversMap]
  rfl

theorem arcPayload (h : Arc Γ A.head A.w A.w.carrier A.θ p i x d)
    (pair : Pf Γ (op i x z) 0) :
    Pf Γ (payload .below A p z) (max d 512+180) := by
  let W := A.w.map Fin.succ
  let Δ := edge W 0 p.succ :: edge W 0 i.succ :: Force.valid W 0 :: Γ.map (rename Fin.succ)
  have u : Force.extend Fin.succ Γ Δ := fun _ k =>
    .tail _ (.tail _ (.tail _ (List.mem_map_of_mem k)))
  have c : Goal Γ (covers A.w i p x) (d+10) :=
    (done (h.below u 0 (get (.tail _ (.tail _ List.mem_cons_self)))
      (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self))).imp.imp.imp.all
  have b : Goal Γ (belowAt A p z i x) (max d 512+156) := by
    unfold belowAt
    exact ((done pair).leftRight ((toActive (A:=A) h.left h.first).leftRight
      ((toActive (A:=A) h.right h.second).leftRight c))).raise (by omega)
  refine (show Goal Γ (payload .below A p z) (max d 512+180) from ?_)
    (payloadSize .below A p z)
  unfold payload
  refine Goal.witness (d:=max d 512+168) i ?_
  rw [Line.rename_ex,belowMap]
  refine Goal.witness (d:=max d 512+156) x ?_
  rw [belowMap]
  exact b

private theorem decideMap (f : Fin n → Fin m) :
    rename f (decidesAt A z i x) = decidesAt (A.map f) (f z) (f i) (f x) := by
  simp only [decidesAt,Line.rename_and,readyMap]
  rfl

theorem decisionPayload (hi : Pf Γ (.mem i A.σ) 24) (hx : Pf Γ (Force.valid A.w x) 512)
    (h : Pf Γ (ready A.w A.u A.σ A.y i x) 10) (pair : Pf Γ (op i x z) 0) :
    Pf Γ (payload .decides A p z) 608 := by
  have b : Goal Γ (decidesAt A z i x) 584 := by
    unfold decidesAt
    exact (done pair).leftRight ((done hi).leftRight ((done hx).leftRight (done h)))
  refine (show Goal Γ (payload .decides A p z) 608 from ?_) (payloadSize .decides A p z)
  unfold payload
  refine Goal.witness (d:=596) i ?_
  rw [Line.rename_ex,decideMap]
  refine Goal.witness (d:=584) x ?_
  rw [decideMap]
  exact b

end QuotientRows

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common
end

