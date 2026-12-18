import Q5Bounds.Q5.Lower.Frontend.CodePermutationOrderRead
import Q5Bounds.Q5.Lower.Frontend.CodePermutationCarrier

/-! # Order preservation for the condition graph -/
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

open Greatest.Permutation.Carrier (relation)

theorem edgeAt (h : CheckRank.Frame Γ b M) (ord : Order.Frame Γ b w.carrier w.order)
    (pairs : Order.pairLaw n ∈ Γ) (a : Pf Γ (graph .condition F M S) 0) (k : Greatest.Permutation.Carrier.Action Γ b F)
    (l : Pf Γ (entry F x u) 0) (r : Pf Γ (entry F y v) 0)
    (xy : Pf Γ (edge w x y) 0) : Pf Γ (edge w u v) (30*T+756) := by
  have e := h.ground.equality
  have p := leftRelation (w:=w) e ord (pad xy (by decide))
  have q := rightRelation (w:=w) e ord (pad xy (by decide))
  exact ord.write (d:=30*T+500) pairs (relation k h a l r p) (relation k h a r r q)

/-- The edge carries both comparisons, so the two explicit validity
assumptions in the order formula are unused. -/
theorem edges (h : CheckRank.Frame Γ b M) (ord : Order.Frame Γ b w.carrier w.order)
    (pairs : Order.pairLaw n ∈ Γ) (a : Pf Γ (graph .condition F M S) 0) (k : Greatest.Permutation.Carrier.Action Γ b F) :
    Pf Γ (preservesOrder w F) (34*T) := by
  have s : depth (preservesOrder w F) ≤ 430 := by
    simp only [preservesOrder,edge,Force.valid,Greatest.Permutation.entryDepth,depth]
    decide
  suffices t : Goal Γ (preservesOrder w F) (30*T+782) from pad (t s) (by decide)
  unfold preservesOrder
  apply Goal.all
  apply Goal.all
  apply Goal.all
  apply Goal.all
  apply Goal.imp
  apply Goal.imp
  apply Goal.imp
  apply Goal.imp
  apply Goal.imp

  let f := Prepared.shiftSlots n 4
  let W := w.map f
  have i := comp (comp (Order.Compose.up Γ) (Order.Compose.up _)) (comp (Order.Compose.up _) (Order.Compose.up _))
  have j := comp i (addContext _ (entry (f F) 3 2))
  have l := comp j (addContext _ (entry (f F) 1 0))
  have z := comp l (addContext _ (Force.valid W 3))
  have t := comp z (addContext _ (Force.valid W 2))
  have c := comp t (addContext _ (edge W 3 1))
  exact done (edgeAt (w:=W) (h.map c) (ord.map c) (c _ pairs)
    (carryGraph c a) (k.map c) (x:=3) (u:=2) (y:=1) (v:=0)
    (get (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))))
    (get (.tail _ (.tail _ (.tail _ List.mem_cons_self)))) (get List.mem_cons_self))

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Symmetry.Image
end
