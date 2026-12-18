import Q5Bounds.Q5.Lower.Frontend.CodeCheckUniqueInduction
import Q5Bounds.Q5.Lower.Frontend.CodeCheckAgree
import Q5Bounds.Q5.Lower.Frontend.CodeComposeLogic
import Q5Bounds.Q5.Lower.Frontend.CodeVerifierSite

/-! # Uniqueness of the check of a ground set at the site -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Decide.CheckUnique
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename)
open GraphKit (depth depth_rename depth_and depth_ex)
open Force
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {x y z a b : Fin n}

open private Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

theorem derive (E : Order.EqEnv Γ)
    (ext : Order.closed n (PureZFCore.sentence .extensionality) ∈ Γ)
    (law : Order.closed n ax ∈ Γ) : Small Γ := by
  refine ofStep ?_ law
  intro m Δ f i a y z old u v
  have c := i _ ext
  rw [Order.closed,Line.rename_comp,show f ∘ (Fin.elim0 : Fin 0 → Fin n) = Fin.elim0 from
    funext (fun j => j.elim0)] at c
  exact advance (E.map i) (get c) old u v

variable {Ω : List (HF.Formula 1)}

theorem deriveAt (E : Order.Equality Ω)
    (ext : closedAtInput (PureZFCore.sentence .extensionality) ∈ Ω)
    (law : closedAtInput ax ∈ Ω) : Small (atSite Ω) :=
  derive ((E.atBase 11).push _)
    (.tail _ (Order.Compose.source (k:=11) ext)) (.tail _ (Order.Compose.source (k:=11) law))

end Q5Bounds.Frontend.SetProof.Decide.CheckUnique
end
