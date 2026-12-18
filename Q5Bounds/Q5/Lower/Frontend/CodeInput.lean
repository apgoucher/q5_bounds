import Q5Bounds.Q5.Lower.Frontend.CodeInduction
import Q5Bounds.Q5.Lower.Frontend.Costed

namespace Q5Bounds.Frontend.CodeInduction
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open Proof

variable {F : Ctx} {Γ : Assumptions F} {k : Nat}

theorem run (p : Form (.raw :: F)) (hp : formulaRank p ≤ k)
    (step : Deduction (scope Γ p) p k k)
    (x : Raw F) (g : Ref Γ ((H F).instantiateFreeTop x))
    {q : Form F} (hq : formulaRank q ≤ k)
    (out : Deduction ((node p).instantiateFreeTop x :: Γ) q k k) :
    Deduction Γ q (k + 2 * F.length + 96) (k + 2 * F.length + Γ.length + 96) := by
  have a := Deduction.allE (b := (H F).imp (node p)) (strong p hp step) x
  have b := Deduction.mp (p := (H F).instantiateFreeTop x)
    (q := (node p).instantiateFreeTop x) a (.hyp g)
  apply (b.cut out).enlarge
  · have rn : formulaRank ((node p).instantiateFreeTop x) = formulaRank (node p) :=
      formulaRank_subst (node p) _
    simp only [formulaRank,rn]
    simp only [formulaRank,node,H,rank_guard]
    omega
  · omega

end Q5Bounds.Frontend.CodeInduction
