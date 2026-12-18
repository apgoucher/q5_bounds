import Q5Bounds.Q5.Lower.Frontend.CodeSitePowerCommonHistory

/-! The three ground filters used by the head's dependent choice.
A condition is active if its projection is in the filter. Comparison
is tested on every common full extension, and the ready relation
uses the original full order and the actual index of a decision. -/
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

inductive Kind
  | member
  | below
  | decides

structure Args (n : Nat) where
  C : Fin n
  R : Fin n
  θ : Fin n
  w : Site n
  u : Fin n
  σ : Fin n
  y : Fin n

def Args.map (a : Args n) (f : Fin n → Fin m) : Args m :=
  ⟨f a.C, f a.R, f a.θ, a.w.map f, f a.u, f a.σ, f a.y⟩

def Args.slots (a : Args n) : Fin 9 → Fin n :=
  Fin.cases a.C (Fin.cases a.R (Fin.cases a.θ (Fin.cases a.w.carrier
    (Fin.cases a.w.order (Fin.cases a.w.names (three a.u a.σ a.y))))))

variable {k : Kind} {A : Args n}

theorem slotsMap (f : Fin n → Fin m) : f ∘ A.slots = (A.map f).slots :=
  funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
    (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
    (Fin.cases rfl (fun i => i.elim0))))))))))

def feeds (A : Args n) (p x : Fin n) :=
  ex (andF (cutF x.succ A.θ.succ 0) (andF (.mem 0 A.C.succ) (entry A.R.succ p.succ 0)))

def activeAt (A : Args n) (p x : Fin n) :=
  andF (Force.valid A.w x) (feeds A p x)

def belowAt (A : Args n) (p z x a : Fin n) :=
  andF (op x a z) (andF (activeAt A p x)
    (andF (activeAt A p a) (covers A.w x p a)))

def decidesAt (A : Args n) (z i s : Fin n) :=
  andF (op i s z) (andF (.mem i A.σ)
    (andF (Force.valid A.w s) (ready A.w A.u A.σ A.y i s)))

def payload (k : Kind) (A : Args n) (p z : Fin n) : HF.Formula n :=
  let a := A.map (Fin.succ ∘ Fin.succ)
  match k with
  | .member => activeAt A p z
  | .below => ex (ex (belowAt a p.succ.succ z.succ.succ 1 0))
  | .decides => ex (ex (decidesAt a z.succ.succ 1 0))

theorem feedsMap (f : Fin n → Fin m) :
    rename f (feeds A p x) = feeds (A.map f) (f p) (f x) := by
  simp only [feeds,Line.rename_ex,Line.rename_and,Order.Compose.renCut]
  rfl

theorem payloadMap (f : Fin n → Fin m) :
    rename f (payload k A p z) = payload k (A.map f) (f p) (f z) := by
  cases k <;> simp only [payload,Line.rename_ex,belowAt,decidesAt,
    activeAt,Line.rename_and,feedsMap,coversMap,readyMap] <;> rfl

def fields (k : Kind) (A : Args n) (r E c p z : Fin n) :=
  andF (op E c r) (andF (doubleton p p c)
    (andF (.mem p A.C) (andF (checkAt E z) (payload k A p z))))

theorem fieldsMap (f : Fin n → Fin m) :
    rename f (fields k A r E c p z) = fields k (A.map f) (f r) (f E) (f c) (f p) (f z) := by
  simp only [fields,Line.rename_and,renCheck,payloadMap]
  rfl

def clause (k : Kind) (A : Args n) (r : Fin n) :=
  let j : Fin n → Fin (n+4) := Fin.succ ∘ Fin.succ ∘ Fin.succ ∘ Fin.succ
  ex (ex (ex (ex (fields k (A.map j) (j r) 3 2 1 0))))

theorem clauseMap (f : Fin n → Fin m) :
    rename f (clause k A r) = clause k (A.map f) (f r) := by
  simp only [clause,Line.rename_ex,fieldsMap]
  rfl

def args : Args 10 := ⟨1,2,3,⟨4,5,6⟩,7,8,9⟩

def test (k : Kind) : BoundedName.Test 9 :=
  ⟨clause k args 0, by decide, by cases k <;> decide +kernel⟩

theorem eval (k : Kind) (A : Args n) (r : Fin n) :
    (test k).atRow A.slots r = clause k A r := by
  change rename _ (clause k args 0) = _
  rw [clauseMap]
  rfl

end QuotientRows

def quotientRules : List GroundRules.Rule :=
  [ (QuotientRows.test .member).rule, (QuotientRows.test .below).rule,
    (QuotientRows.test .decides).rule ]

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common
end

