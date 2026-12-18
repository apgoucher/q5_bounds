import Q5Bounds.Q5.Lower.GraphExistence

namespace Q5Bounds.Q5.Lower.GraphKit
open LaverWA0
open SetArithmetic (rename)
open VonNeumannArithmetic (andF ex)
variable {n : Nat}

def boundedBy (P : HF.Formula (n+1)) : HF.Formula (n+1) :=
  ex (andF (.mem 0 1) (rename (Fin.cases 0 (fun i => i.succ.succ)) P))

def witnessTests (P : HF.Formula (n+1)) : List Test :=
  [ambientTest (ex P), failureTest (.imp P .bot), ambientTest (boundedBy P)]

theorem depth_rename {k : Nat} (f : Fin n → Fin k) (P : HF.Formula n) :
    depth (rename f P) = depth P := by
  induction P generalizing k with
  | all _ ih => rw [rename,depth,depth,ih]
  | imp _ _ ih jh => rw [rename,depth,depth,ih,jh]
  | _ => rfl

theorem depth_ex (P : HF.Formula (n+1)) : depth (ex P) = depth P + 3 := by
  change depth (.imp (.all (.imp P .bot)) .bot) = _
  simp only [depth,Nat.max_zero]

theorem depth_and (P Q : HF.Formula n) : depth (andF P Q) = max (depth P) (depth Q + 1) + 2 := by
  change depth (.imp (.imp P (.imp Q .bot)) .bot) = _
  simp only [depth,Nat.max_zero]

theorem witness_cost (P : HF.Formula (n+1)) :
    size (witnessTests P) ≤ 8 * depth P + 12 * n + 160 := by
  have a := ambientTest_bound (ex P)
  have b := failureTest_bound (.imp P .bot)
  have c := ambientTest_bound (boundedBy P)
  have e : depth (boundedBy P) = depth P + 6 := by
    simp only [boundedBy,depth_ex,depth_and,depth,depth_rename,Nat.zero_max]
  rw [e] at c
  rw [depth_ex] at a
  rw [depth,depth] at b
  rw [witnessTests,size,size,size,size]
  omega

end Q5Bounds.Q5.Lower.GraphKit
