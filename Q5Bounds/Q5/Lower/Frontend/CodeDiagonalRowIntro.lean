import Q5Bounds.Q5.Lower.Frontend.CodeDiagonalEntry
import Q5Bounds.Q5.Lower.Frontend.CodeJointReverseRows

/-! # Matching a condition row on the low diagonal

For a member v of x ∈ L, descend one edge to v ∈ L. If v is the
row ((τ,i),(y,a)), descend twice through ordered pairs. This puts
τ and a in L independently of the types of the four components.
The coordinate now has a level witness, so the exclusion of low
incidents supplies the self-swap of i. At the recursive argument
use the diagonal entry D(a,a).

The two rows in the positive match are the very same row. Introduce
the six witnesses τ,i,y,a,i,a using the established row ordering.
The four source witnesses can then be discharged. In the other
branch use reflexivity with the failed row test.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Greatest.Permutation
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force (Pf get ap pad carry comp)
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_ex depth_rename)
open Order.Compose (Hit Goal done)
open Q5Bounds.Choice.SetForcing.Term (rowF)
open Decide

namespace Diagonal
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {M L c S D x v τ i y a : Fin n}

open private Reverse.repack from Q5Bounds.Q5.Lower.Frontend.CodeJointReverseRows

def rowImage (D S v : Fin n) :=
  ex (ex (ex (ex (ex (ex (rowMatch (up6 D) (up6 S) (up6 v) (up6 v) 5 4 3 2 1 0))))))

theorem rowImageDepth (D S v : Fin n) : depth (rowImage D S v) = 66 := by
  simp only [rowImage,depth_ex,rowMatchDepth]

theorem renRowImage (f : Fin n → Fin m) :
    rename f (rowImage D S v) = rowImage (f D) (f S) (f v) := rfl

theorem rowImageIntro (h : Pf Γ (law D M L) 0) (low : Pf Γ (sub L M) 0)
    (pair : Pf Γ (Reverse.pairClosure M) 0) (pairs : Order.pairLaw n ∈ Γ)
    (r : Pf Γ (rowF v τ i y a) 0) (recArg : Pf Γ (.mem a L) (2^145))
    (index : Pf Γ (swap S τ i i) (2^200)) :
    Pf Γ (rowImage D S v) (2^200+144) := by
  let P := HF.Formula.mem a L
  have e : Pf Γ (entry D a a) (2^145+3) :=
    cite recArg (of_decide_eq_true rfl) (by rw [entryDepth]; decide)
      (selfEntry (Order.extra P h) (Order.extra P low) (Order.extra P pair)
        (.tail _ pairs) (get List.mem_cons_self))
  have z : Goal Γ (rowMatch D S v v τ i y a i a) (2^200+72) :=
    (done r).leftRight ((done r).leftRight ((done index).leftRight (done e)))
  exact Reverse.repack (z ((rowMatchDepth ..).le.trans (by decide)))

end Diagonal

end Q5Bounds.Frontend.SetProof.Greatest.Permutation
end
