import Q5Bounds.Q5.Lower.Frontend.CodeFamilyClean
import Q5Bounds.Q5.Lower.Frontend.CodeFamilyLiveBound

/-! # The check of the number set belongs to the name domain

Apply cleanliness inside the fresh adjunction branch. The coverage
and both defining separations are stable under this extension. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Decide.Family
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force (Pf Site named get carry)
open CheckSeparation
variable {n : Nat} {Γ : List (HF.Formula n)} {w : Site n}
    {W κ L t M S₀ U : Fin n}

theorem live (k : Laws Γ) (a : FamilySite.Data Γ w W κ L t M)
    (cov : Pf Γ (covered W L) (2^243+2^225))
    (values : Pf Γ (describe .values L W W S₀) 0)
    (tags : Pf Γ (describe .tags L S₀ S₀ U) 0) :
    Pf Γ (named w U) (2^243+2^232) := by
  apply liveAtAdjoin k a tags
  let i := Order.added (Graph.adjoin S₀.succ U.succ 0) Γ
  have c := carry i cov
  rw [renCovered] at c
  exact clean (k.map i) (a.map i).nums c (carryDescription i values)
    (carryDescription i tags) (get List.mem_cons_self) w.carrier.succ

end Q5Bounds.Frontend.SetProof.Decide.Family
end
