import Q5Bounds.Q5.Lower.Frontend.CodeRowInputOrder
import Q5Bounds.Q5.Lower.Frontend.CodeDecoderLeft

/-! # Reducing the shared row to additive interchange and the remaining tests

Add two Separation instances to the arithmetic fragment. One compares
iteration histories and the other keeps the two products in the same
induction. The book supplies the inductive set in both uses.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Input
open Q5Bounds.Q5.Lower
open LaverWA0
open CodeInduction
open DecoderArithmetic
open GroundMatrix.Terms
open GraphKit (depth depth_rename)
open private liftClosed from Q5Bounds.Q5.Lower.Frontend.CodeRowInputStep

variable {Ξ : List (HF.Formula 5)}

def combined (n : Nat) :=
  Order.closed n (Values.sep (Unpair.LeftProof.point 1 0)) ::
  Order.closed n (RawSeparate.sepF Iteration.P) ::
  Order.closed n orderSep :: arithmetic n

theorem combinedDepth (n : Nat) : ∀ p ∈ combined n, depth p ≤ 2^246 := by
  intro p h
  rcases List.mem_cons.mp h with rfl | h
  · rw [Order.closed,depth_rename]
    decide +kernel
  rcases List.mem_cons.mp h with rfl | h
  · rw [Order.closed,depth_rename]
    decide +kernel
  rcases List.mem_cons.mp h with rfl | h
  · rw [Order.closed,depth_rename]
    decide +kernel
  exact arithmeticDepth n p h

/-- The interchange rule can also be supplied at the one-slot arity on
the very same fragment, with the seed as a temporary hypothesis. -/
theorem useExchange (i : ∀ p ∈ combined 5, p ∈ Ξ)
    (X : Unpair.LeftProof.Exchange (Order.closed 1 NumberSetup.seed :: combined 1)) :
    Unpair.LeftProof.Exchange (augmented Ξ) := by
  apply Unpair.LeftProof.Exchange.map X (f:=fun _ => 0)
  intro p h
  rcases List.mem_cons.mp h with rfl | h
  · rw [liftClosed]
    exact List.mem_cons_self
  apply List.mem_cons_of_mem
  apply i
  rcases List.mem_cons.mp h with rfl | h
  · rw [liftClosed]
    exact List.mem_cons_self
  rcases List.mem_cons.mp h with rfl | h
  · rw [liftClosed]
    exact .tail _ List.mem_cons_self
  rcases List.mem_cons.mp h with rfl | h
  · rw [liftClosed]
    exact .tail _ (.tail _ List.mem_cons_self)
  obtain ⟨q,k,rfl⟩ := List.mem_map.mp h
  rw [liftClosed]
  exact .tail _ (.tail _ (.tail _ (List.mem_map_of_mem k)))

theorem fromExchange (i : ∀ p ∈ combined 5, p ∈ Ξ)
    (X : Unpair.LeftProof.Exchange (augmented Ξ)) (r : Remaining Ξ) : Shared Ξ := by
  have j : ∀ p ∈ Order.closed 5 orderSep :: arithmetic 5, p ∈ Ξ :=
    fun p h => i p (.tail _ (.tail _ h))
  obtain ⟨_,_,A,_⟩ := rowData (Ξ:=Ξ) (fun p h => j p (.tail _ h))
  have ind : Unpair.LeftProof.Ind (augmented Ξ) := .tail _ (i _ List.mem_cons_self)
  have cmp : Unpair.LeftProof.Compare (augmented Ξ) :=
    .tail _ (i _ (.tail _ List.mem_cons_self))
  exact shared j (Unpair.LeftProof.derive A X ind cmp) r

theorem combine (X : Unpair.LeftProof.Exchange (augmented (combined 5)))
    (r : Remaining (combined 5)) : Shared (combined 5) :=
  fromExchange (fun _ h => h) X r

end Q5Bounds.Frontend.SetProof.Row.Input
end
