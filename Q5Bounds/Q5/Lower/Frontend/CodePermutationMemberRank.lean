import Q5Bounds.Q5.Lower.Frontend.CodePermutationMember
import Q5Bounds.Q5.Lower.Frontend.CodeTotalRow

/-! # A prescribed condition match stays at its input level

Use totality to find a match at the required level. Functionality of the
member relation identifies this witness with the prescribed output, so
equality substitution gives the same level for that output.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Greatest.Permutation.Carrier
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open Force (Pf K carry pad get)
open GraphKit (depth depth_ex)
open GraphKit.Orders (inLevelF dep_in)
open SetArithmetic (rename)
open Order.Compose (renIn)
open Q5Bounds.Frontend.SetProof.Order (EqEnv)
open Decide

variable {n : Nat} {Γ : List (HF.Formula n)} {F S b M x y ν : Fin n}

private theorem moveLevel (e : EqEnv Γ) (r : Pf Γ (.eq x y) (2^210))
    (i : Pf Γ (inLevelF x ν) 24) : Pf Γ (inLevelF y ν) (2^210+12200) := by
  have j : Pf Γ (rename (Fin.cases x (fun _ : Fin 1 => ν)) (inLevelF 0 1)) 24 := by
    rw [renIn]
    exact i
  have k := changeFirst e (inLevelF (0 : Fin 2) 1) ((dep_in ..).trans (by decide))
    (fun _ => ν) r j
  rw [renIn] at k
  exact k

private theorem rankOfImage (ext : Ext Γ) (s : Swaps Γ S)
    (func : Pf Γ (functional F) 0) (h : Pf Γ (member .condition F S x y) 24)
    (im : Pf Γ (Total.image .condition F S ν x) (2^230+3)) :
    Pf Γ (inLevelF y ν) (2^240) := by
  have small := Total.imageSize .condition F S ν x
  rw [Total.image,depth_ex] at small
  refine pad (openAt im (Q:=inLevelF y ν) (by omega) ((dep_in ..).trans (by decide))
    (e:=2^210+12200) ?_) (by decide)
  intro Δ i pair
  have r := carry i h
  rw [renMember] at r
  have sm : price (andF (inLevelF 0 ν.succ) (member .condition F.succ S.succ x.succ 0))
      ≤ K := by unfold price K; omega
  have eq := same (F:=F.succ) (x:=x.succ) (y:=0) (s.eq.map i) (ext.map i) (s.map i)
    (carry i func) (pair.right sm) r
  rw [renIn]
  exact moveLevel (s.eq.map i) eq (pair.left sm)

theorem memberRank (a : CheckRank.Frame Γ b M) (ext : Ext Γ) (nb : Pf Γ (.mem ν b) 24)
    (p : Order.pairLaw n ∈ Γ) (s : Swaps Γ S) (recF : Total.Below Γ F ν)
    (func : Pf Γ (functional F) 0) (l : Pf Γ (inLevelF x ν) 48)
    (h : Pf Γ (member .condition F S x y) 24) :
    Pf Γ (inLevelF y ν) (2^240) := by
  let i := plusHyp Γ (inLevelF x ν)
  have u := Total.condition (a.map i) (ν:=ν) (v:=x) (carry i nb) (Graph.carryPair i p)
    (s.map i) (Total.Below.map recF i) (get List.mem_cons_self)
  exact rankOfImage ext s func h (cite l ((dep_in ..).trans (by decide))
    ((Total.imageSize ..).trans (by decide)) u)

end Q5Bounds.Frontend.SetProof.Greatest.Permutation.Carrier
end
