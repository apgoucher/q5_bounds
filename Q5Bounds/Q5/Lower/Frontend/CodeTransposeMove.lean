import Q5Bounds.Q5.Lower.Frontend.CodeTransposeMoveBase
import Q5Bounds.Q5.Lower.Frontend.CodeMixedMoves

/-! # A used index in a high coordinate has an incident arrow

Use the index itself in the segment predicate. At its value in the
admissible graph, the segment and entry witness the offset. The triple
code belongs to the upper level and is therefore in the oriented table.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Greatest.Permutation.Mixed
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force (Pf K N get ap pad carry comp)
open GraphKit (depth depth_and depth_ex depth_rename)
open GraphKit.Orders (coordinateF dep_coord)
open SetArithmetic (rename)
open Q5Bounds.Frontend.SetProof.Order (extra EqEnv)
open Order.Compose (Hit Goal done iffF renCoord)
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open Decide
open private Line.rename_and Line.rename_ex from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {M S b c p t τ β G i j : Fin n}

theorem moveAtCopy (a : CheckRank.Frame Γ b M) (pair : Order.pairLaw n ∈ Γ)
    (emptyAt : Pf Γ (ex (empty 0)) 512) (table : Pf Γ (Table.defines S M b c p t) 0)
    (hi : Pf Γ (.mem τ b) 0) (out : Pf Γ (N (.mem τ c)) 0)
    (co : Pf Γ (coordinateF τ) 0) (it : Pf Γ (.mem i τ) 512)
    (used : Pf Γ (Table.used p t τ i) 0) (aCopy : Pf Γ (copy p t τ β G) 0) :
    Pf Γ (Switch.moved S τ i) (2^227+48) := by
  have q := Hit.mk aCopy ((copyDepth ..).trans (by decide))
  have seg : Hit Γ (iffF (.mem i β) (Table.side p t τ i)) 26 := q.left.atSlot i
  have side := sideOfUsed a.ground.equality used (pad it (by decide))
  have lo := seg.right.ap side
  have old := q.right.right
  have v : Hit Γ (ex (entry G.succ i.succ 0)) 513 := (old.right.atSlot i).ap it
  refine openAt v.pf (e:=2^227) (by rw [Table.depEntry]; decide)
    ((Switch.movedDepth ..).le.trans (by decide)) ?_
  intro Δ h r
  have u := carry h q.left.pf
  have w := carry h old.left.pf
  rw [Table.renSeg] at u
  rw [Table.renAdm] at w
  have off := offsetOfData (i:=i.succ) (j:=0) u (pad (carry h lo.pf) (by decide)) w r
  have d := carry h table
  have c' := carry h co
  rw [Table.renDefines] at d
  rw [renCoord] at c'
  exact moveOfOffset (a.map h) (Graph.carryPair h pair) (carry h emptyAt) d
    (carry h hi) (carry h out) c' off

theorem moves (a : CheckRank.Frame Γ b M) (pair : Order.pairLaw n ∈ Γ)
    (emptyAt : Pf Γ (ex (empty 0)) 512) (table : Pf Γ (Table.defines S M b c p t) 0)
    (copies : Copies Γ b c p t) : Moves Γ S b c p t := by
  intro m Δ f h τ i hi out co it used
  have w := copies h τ hi out co
  refine pad (openPair (Q:=Switch.moved (f S) τ i) w (e:=2^227+48)
    ((copyDepth ..).trans (by decide)) ((Switch.movedDepth ..).le.trans (by decide)) ?_)
    (by decide)
  intro Θ u aCopy
  have v := comp h u
  have d := carry v table
  have c' := carry u co
  have used' := carry u used
  rw [Table.renDefines] at d
  rw [renCoord] at c'
  rw [Table.renUsed] at used'
  exact moveAtCopy (β:=1) (G:=0) (a.map v) (Graph.carryPair v pair) (carry v emptyAt) d
    (carry u hi) (carry u out) c' (carry u it) used' aCopy

end Q5Bounds.Frontend.SetProof.Greatest.Permutation.Mixed
end
