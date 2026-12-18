import Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
import Q5Bounds.Q5.Lower.Frontend.CodeSetProof
import Q5Bounds.Q5.Lower.GraphWitness

namespace Q5Bounds.Frontend.SetProof
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder

open SetArithmetic (rename)
open GraphKit (depth)

variable {n m k d h : Nat}
  {Δ : List (HF.Formula n)} {p q : HF.Formula n}
open CodeInduction

open private Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

theorem Deriv.cut {s e : Nat} (a : Deriv Δ p k d) (b : Deriv (p :: Δ) q s e) :
    Deriv Δ q (max (max s (price (.imp p q))) k) (max (e+2) d+1) :=
  b.impI.mp a

private theorem renameId (p : HF.Formula n) : rename id p = p := by
  induction p with
  | all p ih =>
    rw [rename, show (Fin.cases 0 (Fin.succ ∘ id) : Fin (_+1) → Fin (_+1)) = id
      from funext (Fin.cases rfl fun _ => rfl),ih]
  | imp p q a b => exact congrArg₂ _ a b
  | _ => rfl

/-- A premise quantified over a set may be used at the fresh slot
of a different binder. Weakening free variables is simultaneous. -/
theorem Deriv.fresh {u : HF.Formula (n+1)} (a : Deriv Δ (.all u) k d) :
    Deriv (Δ.map (rename Fin.succ)) u (max k (price (.all u))) (d+2) := by
  have b := a.subst Fin.succ
  rw [rename] at b
  have c := b.allE 0
  rw [Line.rename_comp,
    show (atSlot (0 : Fin (n+1))) ∘ Fin.cases 0 (Fin.succ ∘ Fin.succ) =
      (id : Fin (n+1) → Fin (n+1)) from funext (Fin.cases rfl fun _ => rfl),renameId] at c
  simpa only [price,depth,GraphKit.depth_rename] using c

end Q5Bounds.Frontend.SetProof
