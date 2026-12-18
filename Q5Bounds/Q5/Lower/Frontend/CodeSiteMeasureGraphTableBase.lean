import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureGraphBoundsBase
import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureGraphRule

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit (depth)
open Order.Compose (Hit Goal done)
open Force (Pf T K get ap pad carry comp named)
open Measure.Pinned (targetSite)
open Prepared.Bearing.HeadSite (expanded)
open Atoms.EqLogic (active)
open private Line.rename_and Line.rename_comp Line.rename_ex from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private Union.opening from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankUnionStageCutoff
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {Ω : List (HF.Formula 1)} {α : Fin 19 → Fin n}
  {U V W M G L δ S B x y z t e r p c N : Fin n}

def imageRow (U e N r : Fin n) :=
  ex (ex (andF (Child U.succ.succ 1)
    (andF (entry e.succ.succ 1 0)
      (andF (.mem 0 N.succ.succ) (Decide.Graph.tag 0 r.succ.succ)))))

namespace GraphTable

def image : BoundedName.Test 3 := ⟨imageRow 1 2 3 0,by decide,by decide +kernel⟩

theorem imageAt (σ : Fin 3 → Fin n) (r : Fin n) :
    image.atRow σ r = imageRow (σ 0) (σ 1) (σ 2) r := rfl

end GraphTable

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
end

