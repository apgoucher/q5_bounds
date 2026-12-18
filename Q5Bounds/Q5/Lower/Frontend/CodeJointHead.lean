import Q5Bounds.Q5.Lower.Frontend.CodeJointHeadTargets
import Q5Bounds.Q5.Lower.Frontend.CodeJointBounded

/-! # Reduction of boundedness to projection at one head

For each test and five live arguments expose the original order
frame, one smaller regular head and the level containing every
argument. The high order remains the one used to interpret the test.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Head
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open GraphKit.Orders (carrierF inLevelF)
open Force (Pf K Site named pad get ap carry comp)
open Order.Compose (Hit Goal done)
open Decide
variable {n m d l : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {w : Site n} {W κ L b M g p c t A S C y z u v x r : Fin n}

open Order.Compose
open Force (T)
variable {r₀ k : Nat} {U h α β : Fin n}

open GraphKit.Orders (limitStage regularF edgeF)
open Source.Forcing.Realize (cofinalHeads goodHead)
open private Line.rename_and Line.rename_ex Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

open Force (progressSite)
open private setupLaws from Q5Bounds.Q5.Lower.Frontend.CodeSetupFacts
variable {Ω : List (HF.Formula 1)}

/-- A condition on all eleven tests, after factoring out the common rank
argument. Membership of each parameter in L is a local hypothesis. -/
def AtHead (Ω : List (HF.Formula 1)) : Prop :=
  ∀ P ∈ Filter.tests, ∀ {m} {Δ : List (HF.Formula m)} {f : Fin 12 → Fin m},
    Force.extend f (site (Filter.context Ω)) Δ →
    ∀ W κ U b M c L, FamilySite.Data Δ (progressSite.map f) W κ U b M →
      Order.Frame Δ b (f progressSite.carrier) (f progressSite.order) →
      Pf Δ (cofinal b) 48 → Level Δ b M c L →
      ∀ τ : Fin 5 → Fin m, (∀ i, Pf Δ (named (progressSite.map f) (τ i)) 512) →
        (∀ i, Pf Δ (.mem (τ i) L) 0) →
        Filter.Low Δ (progressSite.map f) L (τ 0) (Select.tail τ) P

theorem AtHead.bounded (r : AtHead Ω) : Filter.Bounded Ω := by
  intro P h n Γ f i W κ U b M a frame co
  have s := (setupLaws (withCollection (base (Filter.context Ω)))).map i
  apply targets a s co
  intro m Δ g j c L τ lev live inside
  exact r P h (comp i j) _ _ _ _ _ c L (a.map j) (frame.map j)
    (carryCofinal j co) lev τ live inside

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Head
end
