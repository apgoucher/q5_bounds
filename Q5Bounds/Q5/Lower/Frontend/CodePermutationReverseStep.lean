import Q5Bounds.Q5.Lower.Frontend.CodePermutationInsert
import Q5Bounds.Q5.Lower.Frontend.CodePermutationReverseCover
import Q5Bounds.Q5.Lower.Frontend.CodeJointSymmetryCodes

/-! # Closing the two permutation reversals at the actual high rank -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Greatest.Permutation
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force (Pf K get ap pad carry comp)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Order.Compose (iffF)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {G T M x y z v w u a b p q : Fin n} {t : Target}
    {P Q R : HF.Formula n}
open Q5Bounds.Frontend.SetProof.Order (EqEnv extra)

namespace Reverse
open Order.Compose (Hit Goal done)
open Decide
open private Search.Reflection.Operation.Forward.Joint.Symmetry.Image.atLevel
  from Q5Bounds.Q5.Lower.Frontend.CodeJointSymmetryCodes

def pairClosure (M : Fin n) : HF.Formula n :=
  .all (.all (.all ((ordered 2 1 0).imp ((HF.Formula.mem 2 M.succ.succ.succ).imp
    ((HF.Formula.mem 1 M.succ.succ.succ).imp (.mem 0 M.succ.succ.succ))))))

theorem pairClosureAt (h : Pf Γ (pairClosure M) 0) (o : Pf Γ (ordered x y z) 0)
    (l : Pf Γ (.mem x M) 13248) (r : Pf Γ (.mem y M) 13248) : Pf Γ (.mem z M) 13250 := by
  have a : Hit Γ (pairClosure M) 0 := ⟨h,of_decide_eq_true rfl⟩
  have b : Hit Γ ((ordered x y z).imp ((HF.Formula.mem x M).imp
      ((HF.Formula.mem y M).imp (.mem z M)))) 6 := ((a.atSlot x).atSlot y).atSlot z
  exact (((b.ap o).ap l).ap r).pf

theorem pairClosureOf (a : CheckRank.Frame Γ b M) (pair : Order.pairLaw n ∈ Γ)
    (e : Pf Γ (ex (empty 0)) 512) : Pf Γ (pairClosure M) (2^220+80) := by
  refine pad (openAt (Q:=pairClosure M) (e:=2^220+18) e (of_decide_eq_true rfl)
    (of_decide_eq_true rfl) ?_) (by decide)
  intro Θ i o
  change Pf Θ (pairClosure M.succ) _
  suffices g : Goal Θ (pairClosure M.succ) (2^220+18) from g (of_decide_eq_true rfl)
  unfold pairClosure
  apply Goal.all
  apply Goal.all
  apply Goal.all
  apply Goal.imp
  apply Goal.imp
  apply Goal.imp
  have u := comp (Order.Compose.up Θ) (Order.Compose.up _)
  have v := comp u (Order.added (ordered 2 1 0) _)
  have w := comp v (Force.addContext _ (.mem 2 (up4 M)))
  have l := comp w (Force.addContext _ (.mem 1 (up4 M)))
  have k := comp i l
  exact done (Search.Reflection.Operation.Forward.Joint.Symmetry.Image.atLevel (x:=3) (t:=2) (r:=1) (j:=0)
    (a.map k) (Graph.carryPair k pair) (carry l o)
    (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
    (get (.tail _ (.tail _ List.mem_cons_self))))

theorem reverseStep (E : EqEnv Γ) (h : Pf Γ (graph t G M T) 0)
    (u : Member Γ t G T) (k : Pf Γ (pairClosure M) 0)
    (pair : Order.pairLaw n ∈ Γ) : ReverseStep Γ G := by
  intro m Δ f i x y old l
  have a := carryGraph i h
  have q := Hit.mk (readEntry (E.map i) a l) ((reportSmall ..).trans (by decide))
  have m₁ := q.right.left.pf
  have m₂ := pad q.left.pf (show _ ≤ 13248 by decide)
  have c := swapCovers q.right.right.pf (u.map i) old
  have r : Pf Δ (report t (f G) (f M) (f T) y x) (2^203+162) :=
    (done m₁).leftRight ((done m₂).leftRight (done c)) ((reportSmall ..).trans (by decide))
  refine pad (openAt (Q:=entry (f G) y x) (e:=2^203+412)
    (Order.makePairs (Graph.carryPair i pair) y x) (of_decide_eq_true rfl)
    (of_decide_eq_true rfl) ?_) (by decide)
  intro Θ j p
  have t' := carry j r
  rw [renReport] at t'
  have z := pairClosureAt (M:=(f M).succ) (carry (comp i j) k) p (carry j m₁) (carry j m₂)
  exact insertEntry (carryGraph j a) (pad p (by decide)) z t'

theorem symmetricIf (E : EqEnv Γ) (h : Pf Γ (graph t G M T) 0)
    (u : Member Γ t G T) (law : Order.closed n reverseAx ∈ Γ)
    (a : CheckRank.Frame Γ b M) (pair : Order.pairLaw n ∈ Γ)
    (e : Pf Γ (ex (empty 0)) 512) : Pf Γ (symmetric G) (2^220+83) := by
  have i := Force.addContext Γ (pairClosure M)
  exact cite (pairClosureOf a pair e) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
    (closeReverse (reverseStep (E.map i) (carryGraph i h) (u.map i)
      (get List.mem_cons_self) (.tail _ pair)) (.tail _ law))
end Reverse
end Q5Bounds.Frontend.SetProof.Greatest.Permutation
end
