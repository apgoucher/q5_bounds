import Q5Bounds.Q5.Lower.Frontend.CodePermutationDiagonal

/-! # Entry of a low diagonal pair at the chosen code -/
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

namespace Diagonal
open Decide

variable {L D : Fin n}

theorem selfEntry (h : Pf Γ (law D M L) 0) (low : Pf Γ (sub L M) 0)
    (pair : Pf Γ (Reverse.pairClosure M) 0) (pairs : Order.pairLaw n ∈ Γ)
    (l : Pf Γ (.mem x L) 0) : Pf Γ (entry D x x) 13400 := by
  refine pad (openAt (Q:=entry D x x) (e:=13311) (Order.makePairs pairs x x)
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) ?_) (by decide)
  intro Θ i o
  have lo := carry i low
  rw [renSub] at lo
  have k := codeMem (x:=x.succ) (z:=0) (mapLaw i h) lo (carry i pair) (carry i l) o
  rw [Graph.entryEq]
  exact Graph.entryIntro o k

end Diagonal
end Q5Bounds.Frontend.SetProof.Greatest.Permutation
end
