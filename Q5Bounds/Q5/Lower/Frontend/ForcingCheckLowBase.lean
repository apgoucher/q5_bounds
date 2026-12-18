import Q5Bounds.Q5.Lower.Frontend.ForcingHierarchyTableEdge
import Q5Bounds.Q5.Lower.Frontend.ForcingJointReverse
import Q5Bounds.Q5.Lower.Frontend.CodeJointLiveRegular
import Q5Bounds.Q5.Lower.Frontend.CodeGroundFrame
import Q5Bounds.Q5.Lower.Frontend.CodeCheckUnique
import Q5Bounds.Q5.Lower.Frontend.CodeCheckSeparationData

/-! # The least bound on members of a check, and its table -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Hierarchy.FirstHead.CheckLow
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open GraphKit (depth depth_rename depth_and depth_ex)
open GraphKit.Orders (regularF inLevelF dep_in)
open Force (Pf K T N checkAt pad get ap carry comp)
open SetArithmetic (rename two three)
open Order.Compose Order.Compose.Joint
open Decide
open Line.Ground (inductionF progressiveF beforeF depth_induction)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {κ L b s u v z d j t x y A C R h g k U : Fin n}

def minimal (u b : Fin n) :=
  andF (Order.Compose.bounded u b) (.all (.imp (.mem 0 b.succ) (N (Order.Compose.bounded u.succ 0))))

def found (u κ : Fin n) := ex (andF (.mem 0 κ.succ) (minimal u.succ 0))

def seek (s u κ : Fin n) :=
  (HF.Formula.mem s κ).imp ((Order.Compose.bounded u s).imp (found u κ))

def claim (d κ L : Fin n) :=
  (HF.Formula.mem d κ).imp (.all ((checkAt 0 d.succ).imp (.mem 0 L.succ)))

def value (j b κ : Fin n) :=
  andF (.mem b κ) (ex (andF (checkAt 0 j.succ) (minimal 0 b.succ)))

def recordAt (z d κ j b : Fin n) :=
  andF (.mem j d) (andF (ordered j b z) (value j b κ))

def test (z d κ : Fin n) := ex (ex (recordAt z.succ.succ d.succ.succ κ.succ.succ 1 0))

def spec (R C d κ : Fin n) := HF.Formula.all
  (iffF (.mem 0 R.succ) (andF (.mem 0 C.succ) (test 0 d.succ κ.succ)))

def leastP : HF.Formula 3 := seek 0 1 2
def lowP : HF.Formula 3 := claim 0 1 2
def tableP : HF.Formula 3 := test 0 1 2

theorem renMin (f : Fin n → Fin m) (u b : Fin n) :
    rename f (minimal u b) = minimal (f u) (f b) := by
  simp only [minimal,Line.rename_and,rename,N,renBounded]
  rfl

theorem renFound (f : Fin n → Fin m) (u κ : Fin n) :
    rename f (found u κ) = found (f u) (f κ) := by
  simp only [found,Line.rename_ex,Line.rename_and,rename,renMin]
  rfl

theorem renSeek (f : Fin n → Fin m) (s u κ : Fin n) :
    rename f (seek s u κ) = seek (f s) (f u) (f κ) := by
  simp only [seek,rename,renBounded,renFound]

theorem renClaim (f : Fin n → Fin m) (d κ L : Fin n) :
    rename f (claim d κ L) = claim (f d) (f κ) (f L) := by
  simp only [claim,rename,renCheck]
  rfl

theorem renValue (f : Fin n → Fin m) (j b κ : Fin n) :
    rename f (value j b κ) = value (f j) (f b) (f κ) := by
  simp only [value,Line.rename_ex,Line.rename_and,rename,renCheck,renMin]
  rfl

theorem renRecord (f : Fin n → Fin m) (z d κ j b : Fin n) :
    rename f (recordAt z d κ j b) = recordAt (f z) (f d) (f κ) (f j) (f b) := by
  simp only [recordAt,Line.rename_and,rename,Graph.orderedEq,renValue]

theorem renTest (f : Fin n → Fin m) (z d κ : Fin n) :
    rename f (test z d κ) = test (f z) (f d) (f κ) := by
  simp only [test,Line.rename_ex,renRecord]
  rfl

theorem renSpec (f : Fin n → Fin m) (R C d κ : Fin n) :
    rename f (spec R C d κ) = spec (f R) (f C) (f d) (f κ) := by
  simp only [spec,iffF,Line.rename_and,rename,renTest]
  rfl

theorem minDepth (u b : Fin n) : depth (minimal u b) ≤ 68 := by
  have a := boundedDepth u b
  have c := boundedDepth u.succ 0
  simp only [minimal,depth_and,depth,N]
  omega

theorem foundDepth (u κ : Fin n) : depth (found u κ) ≤ 74 := by
  have a := minDepth u.succ 0
  simp only [found,depth_ex,depth_and,depth]
  omega

theorem seekDepth (s u κ : Fin n) : depth (seek s u κ) ≤ 76 := by
  have a := foundDepth u κ
  have c := boundedDepth u s
  simp only [seek,depth]
  omega

theorem claimDepth (d κ L : Fin n) : depth (claim d κ L) ≤ 52 := by
  simp only [claim,depth,CheckSeparation.checkHeight]
  decide

theorem valueDepth (j b κ : Fin n) : depth (value j b κ) ≤ 77 := by
  have a := minDepth (0 : Fin (n+1)) b.succ
  simp only [value,depth_and,depth_ex,depth,CheckSeparation.checkHeight]
  omega

theorem testDepth (z d κ : Fin n) : depth (test z d κ) ≤ 89 := by
  have a := valueDepth (1 : Fin (n+2)) 0 κ.succ.succ
  simp only [test,depth_ex,recordAt,depth_and,depth,CheckSeparation.orderedHeight]
  omega

theorem specDepth (R C d κ : Fin n) : depth (spec R C d κ) ≤ 100 := by
  have a := testDepth 0 d.succ κ.succ
  simp only [spec,iffF,depth_and,depth]
  omega

theorem point (a : Pf Γ (spec R C d κ) 0) (z : Fin n) :
    Hit Γ (iffF (.mem z R) (andF (.mem z C) (test z d κ))) 2 := by
  have t := (Hit.mk a (small (specDepth ..))).atSlot z
  simp only [iffF,Line.rename_and,rename,renTest] at t
  exact t

end Q5Bounds.Frontend.SetProof.Hierarchy.FirstHead.CheckLow
end
