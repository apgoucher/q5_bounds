import Q5Bounds.Q5.Lower.Frontend.CodeJointSymmetryOpen
import Q5Bounds.Q5.Lower.Frontend.CodeJointSymmetryLift

/-! # Sufficiency of a pure four-witness deduction at each refinement -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Symmetry.Image
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force Decide
open GraphKit (depth_rename depth_ex)
open GraphKit (depth)
open SetArithmetic (rename)
variable {n m r : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {w : Site n} {p q x y a b t u J B M g G F H : Fin n}
    {σ τ : Fin r → Fin n}
variable {d e : Nat} {X P : HF.Formula n}

open private setupLaws from Q5Bounds.Q5.Lower.Frontend.CodeSetupFacts
variable {Ω : List (HF.Formula 1)}

def Direct (Ω : List (HF.Formula 1)) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin 12 → Fin m},
    Force.extend f (site (full (inputs Ω))) Δ →
    ∀ W κ U b M, FamilySite.Data Δ (progressSite.map f) W κ U b M →
    Order.Frame Δ b (f progressSite.carrier) (f progressSite.order) →
    Pf Δ (Head.cofinal b) 48 →
    ∀ c L q r, Head.Level Δ b M c L → LowTag.Cut Δ q c L r →
      Pf Δ (Force.valid (progressSite.map f) q) 512 →
      Pf Δ (Force.valid (progressSite.map f) r) 512 →
      Pf Δ (.mem r L) (2^108) → Pf Δ (edge (progressSite.map f) q r) (2^239) →
      Produce Δ (progressSite.map f) M L q r

theorem construction (s : Direct Ω) : Construction Ω := by
  intro m Δ f i W κ U b M a o co c L q r l cut v vr small qr τ _ low
  have lws := (setupLaws (withCollection (base (full (inputs Ω))))).map i
  have ns := (setupNumbers (checks (full (inputs Ω)))).map i
  have u : Setup Δ (progressSite.map f) b M :=
    ⟨a.high,lws.pair,NumberCases.obtainZero lws.nums.seed,
      DecoderArithmetic.Values.closedMap i (retained Ω),ns.data,ns.closed⟩
  intro n Λ l' z
  refine produceWith ?_ (s i W κ U b M a o co c L q r l cut v vr small qr) low z
  intro k Θ g j F H laws
  exact operate laws (sideOfLaws (u.map j) laws)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Symmetry.Image
end
