import Q5Bounds.Q5.Lower.Frontend.CodeGroundList
import Q5Bounds.Q5.Lower.Frontend.CodeComposeLevel
import Q5Bounds.Q5.Lower.Frontend.CodeCheckSeparationData
import Q5Bounds.Q5.Lower.Frontend.CodeSetEqApply

/-! # The check of an ordinal cannot be represented in its own level

Quantify the check, representative and condition inside the induction
predicate. A refinement can replace all three when taking the step. -/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Checked
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename three)
open GraphKit (depth depth_and depth_ex depth_rename)
open GraphKit.Orders (inLevelF dep_in)
open Q5Bounds.Theory (ordinalFormula)
open Order.Compose (Hit Goal done small renIn renOrd ordDepth)
open Force (Pf T Site get ap pad carry comp checkAt carryValid)
open Atoms.EqLogic (eqAt memAt carryEq carryActive renEq)
open Decide (carryCheck renCheck)
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {w : Site n} {f : Fin n → Fin m} {p a b x y z u v k : Fin n}
namespace Rank

def test (w : Site n) (a k y p : Fin n) :=
  (ordinalFormula a).imp ((checkAt k a).imp ((inLevelF y a).imp
    ((Force.valid w p).imp ((eqAt w p k y).imp .bot))))

def claim (w : Site n) (a : Fin n) :=
  HF.Formula.all (.all (.all (test (((w.map Fin.succ).map Fin.succ).map Fin.succ)
    a.succ.succ.succ 2 1 0)))

def prior (w : Site n) (a : Fin n) :=
  HF.Formula.all (.imp (.mem 0 a.succ) (claim (w.map Fin.succ) 0))

theorem testSize (w : Site n) (a k y p : Fin n) : depth (test w a k y p) ≤ 91 := by
  have h := Atoms.EqLogic.eqDepth w p k y
  have i := dep_in y a
  have j := ordDepth a
  have z := Decide.CheckSeparation.checkHeight k a
  simp only [test,depth,Force.valid]
  omega

theorem claimSize (w : Site n) (a : Fin n) : depth (claim w a) ≤ 94 := by
  have h := testSize (((w.map Fin.succ).map Fin.succ).map Fin.succ)
    a.succ.succ.succ 2 1 0
  simp only [claim,depth]
  omega

theorem priorSize (w : Site n) (a : Fin n) : depth (prior w a) ≤ 96 := by
  have h := claimSize (w.map Fin.succ) 0
  simp only [prior,depth]
  omega

theorem testMap (f : Fin n → Fin m) :
    rename f (test w a k y p) = test (w.map f) (f a) (f k) (f y) (f p) := by
  simp only [test,rename,renOrd,renCheck,renIn,renEq,Force.valid]
  rfl

theorem claimMap (f : Fin n → Fin m) :
    rename f (claim w a) = claim (w.map f) (f a) := by
  simp only [claim,rename,testMap]
  rfl

theorem priorMap (f : Fin n → Fin m) :
    rename f (prior w a) = prior (w.map f) (f a) := by
  simp only [prior,rename,claimMap]
  rfl

end Rank

def rankRule : GroundRules.Rule :=
  GroundRules.Rule.induct (n:=3) (Rank.claim ⟨1,2,3⟩ 0) (by decide)
    ((Rank.claimSize ..).trans (by decide))

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Checked
end

