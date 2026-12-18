import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericAnswer
import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericLeastLogic

/-! # One numerical result for all stacks and all emissions of a term

The grammar depth w and the emission shift r are independent. At index i
the intermediate position j is i+w and the position k on the translated
stack is j+r. Both variable queries have the same live value v. A
candidate result must work for every numerical stack realizing the
source assignment, including dummy heads chosen after the result.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan
open Q5Bounds.Q5.Lower
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open LaverWA0 VonNeumannArithmetic CodeInduction
open Source.Forcing.Arithmetic.Test (pairF numeralF tagged)
open Source.Forcing.Decoder (four)
open SetArithmetic (rename)
open GraphKit (depth depth_ex depth_and)
open HistoryAgreement.Graph (Ground)
open Row.Rejection.Term (tripleMap)
open Row.Rejection.Probe.Logic.Special.Alignment (index indexMap indexSize)
open Row.MP (sat satMap)
open private Line.rename_number Line.rename_num Line.rename_pair Line.rename_plus
  Line.rename_and Line.rename_ex from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d k j : Nat} {Γ : List (HF.Formula n)} {ρ : Fin k → Fin n}
   {U T D H σ τ x y i z a N h p b w r u v : Fin n} {good : HF.Formula 1}

namespace Truth
open Least (someIn)

def variableValue (U T τ i v : Fin n) :=
  someIn U (andF (number 0) (andF (tagged 0 0 i.succ) (tripleF T.succ 0 τ.succ v.succ)))

def trackAt (U T σ τ i w r j k v : Fin n) :=
  andF (number j) <| andF (number k) <| andF (plus i w j) <| andF (plus j r k) <|
    andF (variableValue U T σ i v) (variableValue U T τ k v)

def Tracks (U T σ τ N w r : Fin n) :=
  let f := shiftSlots n 4
  each U <| .imp (.mem 0 N.succ) <| someIn U.succ <| someIn U.succ.succ <|
    someIn U.succ.succ.succ <| trackAt (f U) (f T) (f σ) (f τ) 3 (f w) (f r) 2 1 0

def agreement (U T D p τ z u : Fin n) :=
  let s := sat U D p τ
  let v := variableValue U T τ z u
  andF (s.imp v) (v.imp s)

def graphCase (H U T D σ N w x u τ r z p h : Fin n) :=
  (number r).imp <| (number z).imp <| (number p).imp <| (number h).imp <|
    (pairF r z h).imp <| (entryF 0 H h x p).imp <|
      (Tracks U T σ τ N w r).imp <| agreement U T D p τ z u

def emission (H U T D σ N w x u : Fin n) :=
  let f := shiftSlots n 5
  each U <| each U.succ <| each U.succ.succ <| each U.succ.succ.succ <|
    each U.succ.succ.succ.succ <|
      graphCase (f H) (f U) (f T) (f D) (f σ) (f N) (f w) (f x) (f u) 4 3 2 1 0

def total (good : HF.Formula 1) (U T σ N w x u : Fin n) :=
  each U <| (number 0).imp <|
    (Assigned good T.succ σ.succ N.succ w.succ 0).imp (CanHit good 0 x.succ 0 u.succ)

def output (good : HF.Formula 1) (H U T D σ N w x u : Fin n) :=
  andF (number u) <| andF (total good U T σ N w x u) (emission H U T D σ N w x u)

def termClause (good : HF.Formula 1) (i H U T D N w x σ a : Fin n) :=
  (index 0 i N w x).imp <| (number N).imp <| (number w).imp <| (number x).imp <|
    (number a).imp <| (Assigned good T σ N w a).imp <|
      someIn U <| output good H.succ U.succ T.succ D.succ σ.succ N.succ w.succ x.succ 0

def term (good : HF.Formula 1) : HF.Formula 5 :=
  each 2 <| each 3 <| each 4 <| each 5 <| each 6 <|
    termClause good 5 6 7 8 9 4 3 2 1 0

theorem eachDepth (x : Fin n) (p : HF.Formula (n+1)) :
    depth (each x p) = depth p + 2 := by
  simp only [each,depth,Nat.zero_max]

theorem someDepth (x : Fin n) (p : HF.Formula (n+1)) :
    depth (someIn x p) = depth p + 6 := by
  simp only [someIn,depth_ex,depth_and,depth,Nat.zero_max]

theorem valueSize (U T τ i v : Fin n) : depth (variableValue U T τ i v) = 158 := by
  simp only [variableValue,someDepth,depth_and,AddAdvance.numDepth,tagged,depth_ex,
    Row.MP.Tag.size,GuardRewrite.Lookup.tripleDepth,numeralF]
  rfl

theorem tracksSize (U T σ τ N w r : Fin n) : depth (Tracks U T σ τ N w r) ≤ 250 := by
  have ad (i j k : Fin (n+4)) : depth (plus i j k) = 77 := AddAdvance.graphDepth i j k
  simp only [Tracks,trackAt,eachDepth,someDepth,depth,depth_and,AddAdvance.numDepth,
    ad,valueSize]
  decide

theorem graphSize (H U T D σ N w x u τ r z p h : Fin n) :
    depth (graphCase H U T D σ N w x u τ r z p h) ≤ 300 := by
  have t := entrySize (k:=0) (by decide) H h x p
  have s := tracksSize U T σ τ N w r
  simp only [graphCase,agreement,depth,depth_and,Row.MP.satDepth,valueSize,Row.MP.Tag.size,
    AddAdvance.numDepth]
  omega

theorem emissionSize (H U T D σ N w x u : Fin n) :
    depth (emission H U T D σ N w x u) ≤ 310 := by
  simp only [emission,eachDepth]
  exact Nat.add_le_add_right (graphSize ..) 10

theorem totalSize (sg : depth good ≤ 1000) (U T σ N w x u : Fin n) :
    depth (total good U T σ N w x u) ≤ 1200 := by
  have := assignedSize sg T.succ σ.succ N.succ w.succ 0
  have := canHitSize sg (k:=0) (by decide) x.succ 0 u.succ
  simp only [total,eachDepth,depth,AddAdvance.numDepth]
  omega

theorem outputSize (sg : depth good ≤ 1000) (H U T D σ N w x u : Fin n) :
    depth (output good H U T D σ N w x u) ≤ 1220 := by
  have := totalSize sg U T σ N w x u
  have := emissionSize H U T D σ N w x u
  simp only [output,depth_and,AddAdvance.numDepth]
  omega

theorem termClauseSize (sg : depth good ≤ 1000) (i H U T D N w x σ a : Fin n) :
    depth (termClause good i H U T D N w x σ a) ≤ 1250 := by
  have := indexSize (j:=0) (by decide) i N w x
  have := assignedSize sg T σ N w a
  have := outputSize sg H.succ U.succ T.succ D.succ σ.succ N.succ w.succ x.succ 0
  simp only [termClause,depth,AddAdvance.numDepth,someDepth]
  omega

theorem termSize (sg : depth good ≤ 1000) : depth (term good) ≤ 3000 := by
  have := termClauseSize (n:=10) sg 5 6 7 8 9 4 3 2 1 0
  simp only [term,eachDepth]
  omega

end Truth
end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan
end
