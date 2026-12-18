import Q5Bounds.Q5.Lower.Frontend.CodeJointGraphCheck

/-! # All lower levels in the verification of a refinement

The bounded induction that proves totality also gives totality on each
earlier level. Introduce that one universal statement before using
uniqueness and reversal to follow the actual image of a graph entry.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Symmetry.Image
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force Decide
open GraphKit (depth depth_rename depth_and depth_ex)
open SetArithmetic (rename)
open Order.Compose (Hit Goal done)
open Greatest.Permutation (Target graph Swaps Ext cite carryGraph)
open Greatest.Permutation.Reverse (symmetric)
open Greatest.Permutation.Table (defines noSelf Agreement swaps)
open Greatest.Permutation.Total (allLevels allSize)
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {w : Site n} {p q t z b c L M F H S r W κ U : Fin n}

open Greatest.Permutation (uniqueAx)
open Greatest.Permutation.Reverse (reverseAx)

private theorem everyLevel (a : CheckRank.Frame Γ b M)
    (pair : Order.pairLaw n ∈ Γ) (e : Pf Γ (ex (empty 0)) 512)
    (sw : Swaps Γ S) (c : Pf Γ (graph .condition F M S) 0)
    (paid : GroundRules.Ready Γ Greatest.Permutation.Total.rules) :
    Pf Γ (allLevels F b) (2^234+69) := by
  let P := Greatest.Permutation.Reverse.pairClosure M
  let j := Force.addContext Γ P
  have k : Greatest.Permutation.Total.Inputs (P :: Γ) .condition b M F S := by
    refine ⟨a.map j, Order.extra _ c, get List.mem_cons_self, .tail _ pair,
      (paid.map j) (Greatest.Permutation.Total.rule .condition) (.tail _ (.head _)),?_⟩
    intro m Δ f i ν nb r v l
    have y := comp j i
    exact Greatest.Permutation.Total.condition (a.map y) nb (Graph.carryPair y pair) (sw.map y) r l
  exact cite (Greatest.Permutation.Reverse.pairClosureOf a pair e) (of_decide_eq_true rfl)
    ((allSize ..).trans (by decide)) (k.induction ((paid.map j) Greatest.Permutation.Total.inductRule (.head _)))

def scope (Γ : List (HF.Formula n)) (b F H : Fin n) :=
  reversed (checked (allLevels F b :: Γ) F H) F H

theorem enterScope (Γ : List (HF.Formula n)) (b F H : Fin n) :
    Force.extend id Γ (scope Γ b F H) :=
  Atoms.EqLogic.keep fun _ h => .tail _ (.tail _ (.tail _ (.tail _ (.tail _ h))))

theorem finishLevels (v : VerifyAt (allLevels F b :: Γ) w p t S F H)
    (paid : GroundRules.Ready Γ Greatest.Permutation.Total.rules)
    (data : FamilySite.Data Γ w W κ U b M) (ord : Order.Frame Γ b w.carrier w.order)
    (ext : Ext Γ) (law : Order.closed n uniqueAx ∈ Γ) (ns : Order.closed n noSelf ∈ Γ)
    (agreement : Agreement Γ p t)
    (rev : Order.closed n reverseAx ∈ Γ) (pair : Order.pairLaw n ∈ Γ)
    (e : Pf Γ (ex (empty 0)) 512)
    (s : Pf Γ (defines S M b c p t) 0)
    (a : Pf Γ (graph .condition F M S) 0) (h : Pf Γ (graph .name H M F) 0)
    (fixed : Pf Γ (fixes H L) (35*T)) (vp : Pf Γ (Force.valid w p) 512) :
    Pf Γ (witnesses w M L p t) (35*T+325) := by
  have u := swaps data.high.ground.equality ns s agreement
  have k := everyLevel data.high pair e u a paid
  let j := Force.addContext Γ (allLevels F b)
  exact cite k ((allSize ..).trans (by decide)) (witnessDepth w M L p t)
    (v.finish (paid.map j) (data.map j) (ord.map j) (ext.map j)
      (.tail _ law) (.tail _ ns) (agreement.map j) (.tail _ rev) (.tail _ pair)
      (Order.extra _ e) (c:=c) (Order.extra _ s) (Order.extra _ a) (Order.extra _ h)
      (Order.extra _ fixed) (Order.extra _ vp))

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Symmetry.Image
end
