import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureReturnRules
import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureResidueDomain
import Q5Bounds.Q5.Lower.Frontend.CodeSiteRankCollectionPair

/-! Normality ascends by reflecting the regressive graph and retaining
the original constant value and large fiber as witnesses. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Collection
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open Force (T)

namespace Cross.High
variable {r : Nat}

private theorem downRegressive (f : Fin r) :
    Down (.all (.all (.imp (entry f.succ.succ 1 0) (.mem 0 1)))) (40*T) :=
  Down.raise (downAll (downAll (downImp (liftUp (Cross.upEntry f.succ.succ 1 0))
    (downMem 0 1) (of_decide_eq_true rfl)) (of_decide_eq_true rfl))
    (of_decide_eq_true rfl)) (by decide)

private theorem upConstant (i j f a : Fin r) :
    Up (ex (ex (andF (.mem 1 j.succ.succ)
      (andF (.mem 0 i.succ.succ) (andF (Superhuge.subset 0 a.succ.succ)
        (.all (.imp (.mem 0 1) (entry f.succ.succ.succ 0 2)))))))) (90*T) :=
  Up.raise (upEx (upEx (upAnd (upMem 1 j.succ.succ)
    (upAnd (upMem 0 i.succ.succ)
      (upAnd (liftUp (SeedTests.upSubset 0 a.succ.succ))
        (upGuard (liftGuard (guardMem 0)) (downMem 0 1)
          (liftUp (Cross.upEntry f.succ.succ.succ 0 2)) (of_decide_eq_true rfl))
        (of_decide_eq_true rfl)) (of_decide_eq_true rfl))
    (of_decide_eq_true rfl)) (of_decide_eq_true rfl)) (of_decide_eq_true rfl)) (by decide)

theorem upNormal (i j : Fin r)
    (guard : ∀ {m} (a b : Fin m), Guard (Superhuge.mapOn 0 a.succ b.succ))
    (down : ∀ {m} (f a b : Fin m), Down (Superhuge.mapOn f a b) (170*T)) :
    Up (Superhuge.normal i j) (210*T) :=
  Up.raise (upGuard (liftGuard (guardMem i)) (downMem 0 i.succ)
    (upGuard (guard 0 j.succ) (down 0 1 j.succ.succ)
      (upImp (downRegressive 0) (upConstant i.succ.succ j.succ.succ 0 1)
        (of_decide_eq_true rfl)) (of_decide_eq_true rfl))
    (of_decide_eq_true rfl)) (by decide)

end Cross.High
end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Collection
end
