import Q5Bounds.Q5.Lower.Frontend.CodeSiteRankPairName

/-! # Ground predicate for an ordered pair of names

For each unordered pair, tag both arguments with the same empty
condition and take the unordered pair of the tags. Applying this
construction three times gives the Kuratowski pair of the names.
The predicate only tests ground sets and their actual tags.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests.PairName
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open GraphKit (depth)
open Measure.Pinned (targetSite)
open Prepared.Bearing.HeadSite (expanded)
open Force (Pf T K get pad comp carry named tr)
open private Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {Ω : List (HF.Formula 1)} {f : Fin n → Fin m} {α : Fin 19 → Fin n} {w : Force.Site n}
  {B W M δ V p x y z c u v a b : Fin n}
local notation "op" => VonNeumannArithmetic.ordered

def dbl (x y z : Fin n) : HF.Formula n :=
  ex (ex (ex (andF (empty 2) (andF (op x.succ.succ.succ 2 1)
    (andF (op y.succ.succ.succ 2 0) (doubleton 1 0 z.succ.succ.succ))))))

def pair (x y z : Fin n) : HF.Formula n :=
  ex (ex (andF (dbl x.succ.succ x.succ.succ 1)
    (andF (dbl x.succ.succ y.succ.succ 0) (dbl 1 0 z.succ.succ))))

theorem renDbl (f : Fin n → Fin m) (x y z : Fin n) :
    rename f (dbl x y z) = dbl (f x) (f y) (f z) := by
  change rename f (rename (three x y z) (dbl 0 1 2)) = _
  rw [Line.rename_comp,SetArithmetic.three_map]
  rfl

theorem renPair (f : Fin n → Fin m) (x y z : Fin n) :
    rename f (pair x y z) = pair (f x) (f y) (f z) := by
  change rename f (rename (three x y z) (pair 0 1 2)) = _
  rw [Line.rename_comp,SetArithmetic.three_map]
  rfl

theorem pairDepth (x y z : Fin n) : depth (pair x y z) ≤ 100 := by
  change depth (rename (three x y z) (pair 0 1 2)) ≤ 100
  rw [GraphKit.depth_rename]
  decide +kernel

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests.PairName
end
