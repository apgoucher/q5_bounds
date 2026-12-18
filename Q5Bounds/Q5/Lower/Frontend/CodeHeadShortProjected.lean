import Q5Bounds.Q5.Lower.Frontend.CodeHeadShortComparison
import Q5Bounds.Q5.Lower.Frontend.CodeHeadShortMeet

/-! # The name for a ground relation with tags at the projections

The relation R is a ground set of ordered pairs from I × F. The
singleton tag on the check of ⟨x,y⟩ is precisely the cut of y at κ.
The descriptor uses only I, F, R, κ and the carrier of the early site. -/
set_option pp.maxSteps 2500
noncomputable section
namespace Q5Bounds.Frontend.SetProof.HeadForcing
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit (depth)
open Force (Pf K Site get pad ap carry comp checkAt edge carryEdge carryValid)
open Atoms.EqLogic (eqAt memAt carryEq carryActive)
open Foundation (carryMem)
open GraphCollect.Assemble.Gap.Early.Index.DC.First
open Q5Bounds.Theory (ordinalFormula)
open Q5Bounds.Choice (seqFormula)
open Decide (carryCheck)
open Decide.Graph (carryPair)
open Search.Reflection.Operation.Forward.Joint.Lookup.Listing.BoundedName (Table)
open private lower from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankDown
namespace Dependent.Transition
variable {n m d h e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m}
  {p q z s i κ I X Y R B V H L U J T t b y a : Fin n}

namespace Short
open GraphKit.Orders (cutF)
open GraphKit (depth_rename)
open private Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {W : Site n} {v u r x c l F : Fin n}

namespace Projected
open Search.Reflection.Operation.Forward.Joint
open Search.Reflection.Operation.Forward.Joint.Lookup.Listing
open GraphKit (depth_and depth_ex)
open Order.Compose (Hit Goal done)
open private Line.rename_and Line.rename_ex from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {j k u' v' g a' b' : Fin n}
local notation "op" => VonNeumannArithmetic.ordered

def fields (w : Site n) (I F R κ r c l p s x y : Fin n) : HF.Formula n :=
  andF (op x y s) (andF (andF (op c l r) (doubleton p p l))
    (andF (andF (Force.valid w p) (checkAt c s)) (andF (andF (.mem x I) (.mem y F))
      (andF (cutF y κ p) (entry R x y)))))

def clause (w : Site n) (I F R κ r : Fin n) : HF.Formula n :=
  let g : Fin n → Fin (n+6) := Fin.succ ∘ Fin.succ ∘ Fin.succ ∘ Fin.succ ∘ Fin.succ ∘ Fin.succ
  ex (ex (ex (ex (ex (ex
    (fields (w.map g) (g I) (g F) (g R) (g κ) (g r) 5 4 3 2 1 0))))))

theorem fieldsMap (f : Fin n → Fin m) :
    rename f (fields w I F R κ r c l p s x y) = fields (w.map f)
      (f I) (f F) (f R) (f κ) (f r) (f c) (f l) (f p) (f s) (f x) (f y) := by
  simp only [fields,Line.rename_and,Decide.renCheck,Order.Compose.renCut]
  rfl

theorem clauseMap (f : Fin n → Fin m) :
    rename f (clause w I F R κ r) = clause (w.map f) (f I) (f F) (f R) (f κ) (f r) := by
  simp only [clause,Line.rename_ex,fieldsMap]
  rfl

theorem fieldsSize (w : Site n) (I F R κ r c l p s x y : Fin n) :
    depth (fields w I F R κ r c l p s x y) ≤ 100 := by
  have h : depth (cutF y κ p) ≤ 70 := GraphKit.Orders.dep_cut ..
  have l' : depth (doubleton p p l) ≤ 30 := of_decide_eq_true rfl
  have ep : depth (entry R x y) = 24 := rfl
  simp only [fields,depth_and,Force.valid,depth,Decide.CheckSeparation.checkHeight,
    Decide.CheckSeparation.orderedHeight,ep]
  omega

theorem clauseSize (w : Site n) (I F R κ r : Fin n) : depth (clause w I F R κ r) ≤ 120 := by
  simp only [clause,depth_ex]
  have big {d : Nat} (h : d ≤ 100) : d+3+3+3+3+3+3 ≤ 120 := by omega
  exact big (fieldsSize ..)

def test : BoundedName.Test 5 :=
  ⟨clause (n:=6) ⟨5,5,5⟩ 1 2 3 4 0,by decide,(clauseSize ..).trans (by decide)⟩

def args (w : Site n) (I F R κ : Fin n) : Fin 5 → Fin n :=
  Fin.cases I (Fin.cases F (three R κ w.carrier))

theorem atRow (w : Site n) (I F R κ r : Fin n) :
    test.atRow (args w I F R κ) r = clause w I F R κ r := by
  unfold BoundedName.Test.atRow test
  dsimp only
  rw [clauseMap]
  rfl

theorem params (f : Fin n → Fin m) : f ∘ args w I F R κ =
    args (w.map f) (f I) (f F) (f R) (f κ) :=
  funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
    (Fin.cases rfl fun i => i.elim0)))))

structure Fact (Γ : List (HF.Formula n)) (w : Site n) (I F R κ p x y : Fin n) : Prop where
  valid : Pf Γ (Force.valid w p) 512
  ix : Pf Γ (.mem x I) 512
  member : Pf Γ (.mem y F) 512
  cut : Pf Γ (cutF y κ p) 512
  row : Pf Γ (entry R x y) 512

theorem Fact.map (u : Fact Γ w I F R κ p x y) (j : Force.extend f Γ Δ) :
    Fact Δ (w.map f) (f I) (f F) (f R) (f κ) (f p) (f x) (f y) := by
  have cut := carry j u.cut
  rw [Order.Compose.renCut] at cut
  exact ⟨carryValid j u.valid,carry j u.ix,carry j u.member,cut,carry j u.row⟩

theorem includeRow (h : Fact Γ w I F R κ p x y)
    (xy : Pf Γ (op x y s) 0) (check : Pf Γ (checkAt c s) 0)
    (tag : Pf Γ (doubleton p p l) 0) (o : Pf Γ (op c l r) 0) :
    Pf Γ (clause w I F R κ r) 800 := by
  have ans : Goal Γ (clause w I F R κ r) 800 := by
    unfold clause
    refine Goal.witness (d:=788) c ?_
    simp only [Line.rename_ex]
    refine Goal.witness (d:=776) l ?_
    simp only [Line.rename_ex]
    refine Goal.witness (d:=764) p ?_
    simp only [Line.rename_ex]
    refine Goal.witness (d:=752) s ?_
    simp only [Line.rename_ex]
    refine Goal.witness (d:=740) x ?_
    simp only [Line.rename_ex]
    refine Goal.witness (d:=728) y ?_
    simp only [fieldsMap]
    have last := ((done h.ix).leftRight (done h.member)).leftRight ((done h.cut).leftRight (done h.row))
    exact ((done xy).leftRight (((done o).leftRight (done tag)).leftRight
      (((done h.valid).leftRight (done check)).leftRight last))).raise (by decide)
  exact ans ((clauseSize ..).trans (by decide))

end Projected
end Short
end Dependent.Transition
end Q5Bounds.Frontend.SetProof.HeadForcing
end

