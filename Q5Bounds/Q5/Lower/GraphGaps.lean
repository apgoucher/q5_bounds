import Q5Bounds.Q5.Lower.GraphWitness

namespace Q5Bounds.Q5.Lower.GraphKit
open LaverWA0
open SetArithmetic (rename two)
open VonNeumannArithmetic (ex andF)

def stageAbove (P : HF.Formula 1) : HF.Formula 2 :=
  andF (.mem 1 0) (rename (fun _ => 0) P)

def boundedStage (P : HF.Formula 1) : HF.Formula 2 :=
  ex (andF (.mem 0 2) (rename (two 0 1) (stageAbove P)))

def gapTests (P : HF.Formula 1) : List Test :=
  [ambientTest P, failureTest (.imp (stageAbove P) .bot), ambientTest (boundedStage P)]

theorem gapTests_append (P : HF.Formula 1) (ts : List Test) :
    size (gapTests P ++ ts) ≤ max (8 * depth P + 164) (size ts + 18) := by
  have first := ambientTest_bound P
  have second := failureTest_bound (.imp (stageAbove P) .bot)
  have third := ambientTest_bound (boundedStage P)
  have a : depth (stageAbove P) = depth P + 3 := by
    change max 0 (max (depth (rename (m := 2) (fun _ => 0) P)) 0 + 1) + 1 + 1 = _
    rw [depth_rename]; omega
  have b : depth (boundedStage P) = depth P + 9 := by
    let Q := rename (two (0 : Fin 3) 1) (stageAbove P)
    have q : depth Q = depth P + 3 := (depth_rename ..).trans a
    change max (max (max (max 0 (max (depth Q) 0 + 1) + 1) 0 + 1) 0 + 1 + 1) 0 + 1 = _
    omega
  rw [depth,a,depth] at second
  rw [b] at third
  rw [gapTests,List.cons_append,List.cons_append,List.cons_append,List.nil_append,size,size,size]
  omega

theorem gapTests_size (P : HF.Formula 1) :
    size (gapTests P) ≤ 8 * depth P + 164 := by
  have h := gapTests_append P []
  rw [List.append_nil,show size [] = 24 by rfl] at h
  omega

end Q5Bounds.Q5.Lower.GraphKit
