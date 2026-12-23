import Q5Bounds.Q5.Lower.Frontend.ForcingHeadSitePack
import Q5Bounds.Q5.Lower.Frontend.CodeSetupFacts

/-! # Discharging the graph and pin fields from a local forcing proof -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open Source.Forcing Source.Forcing.Realize
open Q5Bounds.Choice.SetForcing
open SetArithmetic (rename)
open GraphKit
open Force

open private Line.Ground.depth_bound from Q5Bounds.Q5.Lower.Frontend.CodeLineGround
variable {Ω : List (HF.Formula 1)} {s : HF.Formula 1}

abbrev atHead (s : HF.Formula 1) :=
  tr (⟨14,15,16⟩ : Site 19) 13 (fun _ => 17) s

theorem atHead_eq (s : HF.Formula 1) :
    rename shift (tr location 0 checkSlots s) = atHead s := by
  rw [tr,Line.Ground.renameTranslate]
  rfl

/-- Exactly the overhead for opening and discharging the graph and pin
fields is reserved from the local forcing budget. -/
theorem fromHead (sm : depth s ≤ 2^246)
    (body : Pf (expanded Ω) (atHead s) (floorHeight-630)) :
    Pf (localAt Ω R) (tr location 0 checkSlots s) floorHeight := by
  have a : depth (tr location 0 checkSlots s) ≤ 86 + 4 * depth s :=
    Line.Ground.depth_bound ..
  have b : price (tr location 0 checkSlots s) + 64 ≤ K := by
    unfold price K
    omega
  rw [← atHead_eq] at body
  exact pad (useFacts b body) (by decide)

end Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite
end
