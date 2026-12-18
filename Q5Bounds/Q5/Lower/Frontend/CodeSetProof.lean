import Q5Bounds.Q5.Lower.Frontend.CodeSearchOrder
import Q5Bounds.Q5.Lower.Frontend.CodeForceImpIntro

/-! # Open natural deduction in the pure language of sets

The slots are set variables. Every use of a set axiom, including the
laws of equality, must be supplied in the hypotheses or by a cut.
The two indices bound rank and extra height after interpretation.
-/
namespace Q5Bounds.Frontend.SetProof
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open SetArithmetic (rename)
open GraphKit (depth)
open CodeInduction (top)
open CodeInduction.Line (read)
open CodeInduction.Line.Ground (old)
open Source (Deduction)
open RawAccessibleNames (guard)
def atSlot {n : Nat} (i : Fin n) : Fin (n+1) → Fin n := Fin.cases i id

def price {n : Nat} (p : HF.Formula n) : Nat := 24 + 4 * depth p

inductive Deriv : {n : Nat} → List (HF.Formula n) → HF.Formula n → Nat → Nat → Prop
  | hyp {n : Nat} {Δ : List (HF.Formula n)} {p} (i : p ∈ Δ) : Deriv Δ p 0 0
  | impI {n : Nat} {Δ : List (HF.Formula n)} {p q k d} (a : Deriv (p :: Δ) q k d) :
      Deriv Δ (.imp p q) (max k (price (.imp p q))) (d+2)
  | mp {n : Nat} {Δ : List (HF.Formula n)} {p q k d r e}
      (f : Deriv Δ (.imp p q) k d) (x : Deriv Δ p r e) :
      Deriv Δ q (max k r) (max d e+1)
  | classical {n : Nat} {Δ : List (HF.Formula n)} {p k d}
      (a : Deriv Δ (.imp (.imp p .bot) .bot) k d) :
      Deriv Δ p (max k (price p)) (d+8)
  | allI {n : Nat} {Δ : List (HF.Formula n)} {p k d}
      (a : Deriv (Δ.map (rename Fin.succ)) p k d) :
      Deriv Δ (.all p) (max k (price (.all p))) (d+4)
  | allE {n : Nat} {Δ : List (HF.Formula n)} {p k d}
      (a : Deriv Δ (.all p) k d) (i : Fin n) :
      Deriv Δ (rename (atSlot i) p) (max k (price (.all p))) (d+2)
  | subst {n m : Nat} {Δ : List (HF.Formula n)} {p k d} (a : Deriv Δ p k d)
      (σ : Fin n → Fin m) : Deriv (Δ.map (rename σ)) (rename σ p) k d
  | weaken {n : Nat} {Δ Θ : List (HF.Formula n)} {p k d} (a : Deriv Δ p k d)
      (incl : ∀ u ∈ Δ, u ∈ Θ) : Deriv Θ p k d
  | enlarge {n : Nat} {Δ : List (HF.Formula n)} {p k d r e} (a : Deriv Δ p k d)
      (rk : k ≤ r) (ht : d ≤ e) : Deriv Δ p r e

end Q5Bounds.Frontend.SetProof
