import Q5Bounds.Q5.Lower.Frontend.CodeJointGraphLocal
import Q5Bounds.Q5.Lower.Frontend.CodePermutationOrderRule
import Q5Bounds.Q5.Lower.Frontend.CodePermutationCarrierOutside
import Q5Bounds.Q5.Lower.Frontend.CodeTransposeMoveLimit

/-! # From bounded ordinal copies to all five graph checks

At a high coordinate the same offset both displaces the mixed rows and
bounds the support of the permutation. The latter fact pays for the
recursive comparison of conditions inside a single history.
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

open Greatest.Permutation.Mapped (cleanAx)
open Greatest.Permutation.Mixed (Copies moves meetOfMoves)
open Greatest.Permutation.Carrier (Data)

open Greatest.Permutation.Carrier (comparisonRule limitedOfHigh Limited rawOfValid)
open Greatest.Permutation.Table (equalAx renDefines)
open Greatest.Permutation.Mixed (supportAtHigh)
open Order.Compose (raw depthRaw)

theorem localOfCopies (table : Pf Γ (defines S M b c p t) 0)
    (law : Order.closed n equalAx ∈ Γ)
    (compare : Order.closed n comparisonRule.sentence ∈ Γ)
    (cp : Copies Γ b c p t) : LocalTests Γ b c M p t S F H := by
  let Θ := scope Γ b F H
  let j := enterScope Γ b F H
  intro frame
  have copies : Copies Θ b c p t := cp.map j
  have tb : Pf Θ (defines S M b c p t) 0 := Order.extra _ (Order.extra _
    (Order.extra _ (Order.extra _ (Order.extra _ table))))
  have limited : Limited Θ S := by
    apply limitedOfHigh frame.ord tb
    intro m Δ f i τ hi lo co
    have moved := carry i tb
    rw [renDefines] at moved
    exact supportAtHigh (frame.high.ground.equality.map i) (frame.ext.map i)
      (DecoderArithmetic.Values.closedMap (comp j i) law) moved (copies.map i) hi lo co
  exact ⟨copies,fun size body => frame.useAction
    (DecoderArithmetic.Values.closedMap j compare) (frame.boundsOfLimited limited) size body⟩

theorem rawAtRefinement (o : Order.Frame Γ b w.carrier w.order)
    (h : Pf Γ (Force.valid w p) 512) : Pf Γ (Order.Compose.raw p) 1024 := by
  let P := Force.valid w p
  let j := Force.addContext Γ P
  have ok : Pf (P :: Γ) (.mem p (id w.carrier)) 0 := get List.mem_cons_self
  exact pad (cite (Q:=Order.Compose.raw p) (e:=256) h (of_decide_eq_true rfl) ((depthRaw p).trans (by decide))
    (rawOfValid (o.map j) ok)) (by decide)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Symmetry.Image
end
