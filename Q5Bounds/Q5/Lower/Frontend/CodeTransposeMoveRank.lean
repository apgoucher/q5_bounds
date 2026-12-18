import Q5Bounds.Q5.Lower.Frontend.CodeFamilyBounds

/-! # The ambient bound for pairs of indices at a coordinate

Both endpoints belong to the level at τ. An intermediate s with
τ ∈ s ∈ b gives the two rank increases for their ordered pair. This
bounds the existing entry code even if the candidate graph has
arbitrary other members.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Greatest.Permutation.Mixed
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force (Pf pad carry)
open Order.Compose (Hit done memOfIn)
open Decide
variable {n : Nat} {Γ : List (HF.Formula n)} {b M τ a w d : Fin n}

theorem pairAtCoordinate (high : CheckRank.Frame Γ b M) (hi : Pf Γ (.mem τ b) 0)
    (l : Pf Γ (.mem a τ) 0) (r : Pf Γ (.mem w τ) 0)
    (o : Pf Γ (VonNeumannArithmetic.ordered a w d) 0) : Pf Γ (.mem d M) (2^115) := by
  have lt := pad hi (show 0 ≤ 24 by decide)
  have low := high.below lt
  have st := high.limit lt
  let P := andF (.mem τ.succ 0) (.mem 0 b.succ)
  have f := Order.added P Γ
  have top := high.map f
  have mid := top.below st.opened.right.pf
  have k := carry f o
  rw [Graph.orderedEq] at k
  have h := Order.Compose.Rank.pairRank (low.map f) mid top.layer
    st.opened.left.pf st.opened.right.pf
    (Hit.mk (pad k (by decide)) ((Graph.ordDepth ..).trans (by decide)))
    (Order.Compose.Rank.carryIn f (low.contains l))
    (Order.Compose.Rank.carryIn f (low.contains r))
  have out := memOfIn top.layer.unif top.lev h
  exact pad (st.elim (p:=.mem d M) ((done out).raise (e:=2^100+1786) (by decide))
    (of_decide_eq_true rfl)) (by decide)

end Q5Bounds.Frontend.SetProof.Greatest.Permutation.Mixed
end
