import Q5Bounds.Q5.Lower.Frontend.ForcingGraphIndexNewTotal

/-! # Check names as a special case of the common graph recursion -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Hierarchy.FirstHead.CheckLow.Build
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open GraphKit (depth)
open Force (K checkAt)
open Source.Forcing.Realize.Critical (context)
open SetArithmetic (rename)
variable {n m : Nat}

def available (x : Fin n) := ex (checkAt 0 x.succ)

theorem renAvail (f : Fin n → Fin m) (x : Fin n) :
    rename f (available x) = available (f x) :=
  Compute.availableMap (k:=.check) f x

theorem availDepth (x : Fin n) : depth (available x) ≤ 52 := Compute.availableDepth .check x

def predicate : HF.Formula 1 := available 0
def allChecks : HF.Formula 0 := .all predicate

theorem predicateDepth : depth predicate ≤ 52 := availDepth _

theorem atSetup :
    Source.Deduction context (GraphKit.ambient allChecks Fin.elim0) K (2^253+9946) :=
  Compute.atSetup .check

end Q5Bounds.Frontend.SetProof.Hierarchy.FirstHead.CheckLow.Build
end
