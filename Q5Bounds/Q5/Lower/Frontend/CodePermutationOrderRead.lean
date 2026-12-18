import Q5Bounds.Q5.Lower.Frontend.CodeJointGraphDomain
import Q5Bounds.Q5.Lower.Frontend.CodeJointLowCompare

/-! # Right endpoint of the edge in the stored order

The graph encodes an edge x ≤ y by a pair witnessing the two
comparisons x ≤ y and y ≤ y. The endpoint in its description may
have another name. Decode it by pair injectivity and substitute in
both arguments of the diagonal comparison. Each comparison can
subsequently be mapped in its own history, then reassembled with
Pairing. There is no requirement to compare the histories.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Symmetry.Image
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force Decide
open GraphKit (depth depth_rename depth_and depth_ex)
open GraphKit.Orders (relationF dep_relation)
open SetArithmetic (rename)
open Order.Compose (Hit Goal done small)
open Greatest.Permutation (pairInj changeTwo graph carryGraph)
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {w : Site n} {x y z u v b M F S : Fin n}

private theorem moveDiagonal (E : Order.EqEnv Γ) (h : Pf Γ (VonNeumannArithmetic.ordered x y z) 24)
    (k : Pf Γ (VonNeumannArithmetic.ordered u v z) 24) (a : Pf Γ (relationF b v v) 48) :
    Pf Γ (relationF b y y) 12736 := by
  have e := (pairInj E k h).2
  have r : depth (relationF (2 : Fin 3) 0 1) ≤ 1000 := (dep_relation ..).trans (by decide)
  have c := changeTwo (e:=48) E (relationF (2 : Fin 3) 0 1) r (fun _ => b) e e
  rw [Order.renameRelation,Order.renameRelation] at c
  exact c a

theorem rightRelation (E : Order.EqEnv Γ) (o : Order.Frame Γ b w.carrier w.order)
    (h : Pf Γ (edge w x y) 512) : Pf Γ (relationF b y y) 12880 := by
  let P := andF (VonNeumannArithmetic.ordered x.succ y.succ 0) (.mem 0 w.order.succ)
  let Q := Order.body b.succ 0
  have hit : Hit Γ (ex P) 512 := ⟨h,of_decide_eq_true rfl⟩
  have r : Hit (P :: Γ.map (rename Fin.succ)) (ex (ex Q)) 155 :=
    ⟨ap ((o.openedAt P).fromEdges 0) hit.opened.right.pf,(Order.bodyDepth ..).trans (by decide)⟩
  have i := comp (Order.added (ex Q) (P :: Γ.map (rename Fin.succ))) (Order.added Q _)
  have ord := carry i hit.opened.left.pf
  rw [Order.renameOrdered] at ord
  have k := r.opened.opened
  have t := moveDiagonal ((E.next P).map i) (b:=b.succ.succ.succ)
    ord k.left.pf k.right.right.pf
  refine hit.elim (e:=12832) ?_ (small (dep_relation ..))
  rw [Order.renameRelation]
  refine r.elim (e:=12784) ?_
  rw [Order.renameRelation]
  refine r.opened.elim (e:=12736) ?_
  rw [Order.renameRelation]
  exact done t

open private LowTag.Cut.readEdge from Q5Bounds.Q5.Lower.Frontend.CodeJointLowCompare

theorem leftRelation (E : Order.EqEnv Γ) (o : Order.Frame Γ b w.carrier w.order)
    (h : Pf Γ (edge w x y) 512) : Pf Γ (relationF b x y) 5318 :=
  LowTag.Cut.readEdge E o h

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Symmetry.Image
end
