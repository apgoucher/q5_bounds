import Q5Bounds.Q5.Lower.Frontend.CodeJointHomogeneous
import Q5Bounds.Q5.Lower.Frontend.CodeJointProjected
import Q5Bounds.Q5.Lower.Frontend.CodeJointHead

/-! # From a homogeneous projection to the complete list of filters

All five names are fixed before choosing the level. The condition
being restricted is arbitrary after the level has been chosen.
The order problem is independent of the eleven formula templates. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force Decide
open GraphKit (depth depth_rename)
open SetArithmetic (rename)
open private setupLaws from Q5Bounds.Q5.Lower.Frontend.CodeSetupFacts
variable {n m : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {b M L U W κ q t r c : Fin n} {f : Fin n → Fin m}
variable {Ω : List (HF.Formula 1)} {P : HF.Formula 5}

abbrev above (Ω : List (HF.Formula 1)) := closedAtInput LowTag.law :: Ω

abbrev full (Ω : List (HF.Formula 1)) := Filter.context (above Ω)

theorem levelLaw (Ω : List (HF.Formula 1)) :
    Order.closed 12 LowTag.law ∈ site (full Ω) :=
  extraAt (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (List.mem_append_right _ List.mem_cons_self))))))

def Orders (Ω : List (HF.Formula 1)) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin 12 → Fin m},
    Force.extend f (site (full Ω)) Δ →
    ∀ W κ U b M, FamilySite.Data Δ (progressSite.map f) W κ U b M →
    Order.Frame Δ b (f progressSite.carrier) (f progressSite.order) →
    Pf Δ (Head.cofinal b) 48 → Homogeneous Δ (progressSite.map f) b M

theorem Orders.atHead (t : Orders Ω) : Head.AtHead (above Ω) := by
  intro P h n Γ f i W κ U b M c L a o co lev τ live low
  have d : Homogeneous Γ (progressSite.map f) b M := t i W κ U b M a o co
  have s := (setupLaws (withCollection (base (full Ω)))).map i
  have k := (setupNumbers (checks (full Ω))).map i
  have law := DecoderArithmetic.Values.closedMap i (levelLaw Ω)
  have r : Filter.Projected Γ (progressSite.map f) L (τ 0) (Select.tail τ) P :=
    Homogeneous.project d a.high o s.pair k.data.order k.closed law (Filter.bounds h)
      τ lev live (fun j => pad (low j) (by decide))
  intro m Δ g j
  exact Filter.Projected.ofZero r lev.frame s.pair (NumberCases.obtainZero s.nums.seed)
    (pad (low 0) (by decide)) j

theorem Orders.bounded (t : Orders Ω) : Filter.Bounded (above Ω) :=
  Head.AtHead.bounded (Orders.atHead t)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint
end
