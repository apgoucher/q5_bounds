import Q5Bounds.Q5.Lower.Frontend.CodeSiteSeed
import Q5Bounds.Q5.Lower.Frontend.CodeJointGraphTable
import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicFunding

/-! # Payment of the parser's three arithmetic inputs in the actual graph theory

The modus ponens test already belongs to the verifier registrations.
Only the new common-multiple test needs an extra ground filter law.
It stays in the ambient theory so the verifier row remains unchanged. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup
open Q5Bounds.Q5.Lower
open LaverWA0
open CodeInduction
open Force
open GraphKit (depth)
open Row.Rejection (registrations smallRegistrations)
open Symmetry.Image (selected graphRules)

variable {Ω : List (HF.Formula 1)} {R : HF.Formula 6}

def seedAmbient (Ω : List (HF.Formula 1)) :=
  Mono.Extra.install [Prepared.Parse.test] Ω

theorem seedBackground (h : Background Ω) : Background (seedAmbient Ω) :=
  Mono.Extra.background (by
    intro u hu
    obtain rfl := List.mem_singleton.mp hu
    exact Prepared.Parse.testDepth.trans (by decide)) h

abbrev seedSelected (rs : List GroundRules.Rule) (Ω : List (HF.Formula 1)) :=
  selected rs registrations (seedAmbient Ω)

theorem seedFunded (rs : List GroundRules.Rule) (h : Background Ω) :
    Background (seedSelected rs Ω) :=
  registered (graphRules ++ rs) smallRegistrations (Symmetry.Image.fundAll (seedBackground h))

theorem seedOrders (rs : List GroundRules.Rule) (Ω : List (HF.Formula 1)) :
    Orders (Joint.augment (baseList (seedSelected rs Ω))) :=
  Symmetry.Image.orders (Symmetry.Image.construction
    (Symmetry.Image.direct rs registrations (seedAmbient Ω)))

theorem seedImage (rs : List GroundRules.Rule) (Ω : List (HF.Formula 1))
    (sm : depth R ≤ 2^252) :
    ∀ u ∈ Prepared.Parse.extras, Pf (Prepared.localAt (target (seedSelected rs Ω)) R)
      (tr Prepared.location 0 Prepared.checkSlots u) floorHeight := by
  apply seedFacts (seedOrders rs Ω) _ _ sm
  · exact Mono.Extra.contains registrations _ _
      (List.mem_append_right _ List.mem_cons_self)
  · exact List.mem_append_right _ (List.mem_append_right _
      (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self))))))

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup
end
