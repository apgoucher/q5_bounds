import Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseRows
import Q5Bounds.Q5.Lower.Frontend.CodePermutationRows

/-! # Recover all typed arguments of the observed row

The typing witness for a member of a raw condition need not use the
particular four entries seen in a trigger. Injectivity of all three pairs
transports the four bounds to those entries at once.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five.Mixing
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit
open Force (Pf get carry pad ap)
open private Line.rename_comp Line.rename_and Line.rename_ex Line.rename_number
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open Q5Bounds.Frontend.SetProof.Order
open Order.Compose
open Q5Bounds.Theory (ordinalFormula)
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {Ω : List (HF.Formula 1)} {f : Fin 19 → Fin n} {b x c L N : Fin n}

open Q5Bounds.Choice.SetForcing.Term (rowF hasF unionF)
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open GraphKit.Orders (stepF dep_fire inLevelF cutF dep_cut)
open Q5Bounds.Frontend.SetProof.Decide
variable {M V H B D η e w τ i p y a δ T g t ρ U C : Fin n} {Q : HF.Formula n}

open GraphKit.Orders (coordinateF dep_coord dep_in)
open Greatest.Permutation (Row openRow)

def typedParts (τ i x a : Fin n) :=
  andF (coordinateF τ) (andF (.mem i τ) (andF (inLevelF x τ) (inLevelF a τ)))

theorem renParts (σ : Fin n → Fin m) (τ i x a : Fin n) :
    rename σ (typedParts τ i x a) = typedParts (σ τ) (σ i) (σ x) (σ a) := by
  simp only [typedParts,Line.rename_and,renCoord,renIn,rename]

theorem partsSize (τ i x a : Fin n) : depth (typedParts τ i x a) ≤ 430 := by
  have c := dep_coord τ
  have l := dep_in x τ
  have r := dep_in a τ
  simp only [typedParts,depth_and,depth]
  omega

theorem typedSize (w τ i x a : Fin n) : depth (typed w τ i x a) ≤ 430 := by
  have c := dep_coord τ
  have l := dep_in x τ
  have r := dep_in a τ
  have z : depth (rowF w τ i x a) ≤ 64 := of_decide_eq_true rfl
  simp only [typed,depth_and,depth]
  omega

variable {τ' i' x' a' j k j' k' : Fin n}

theorem atParts (E : EqEnv Γ) (l : Row Γ w τ' i' x' a' j k)
    (r : Row Γ w τ i x a j' k') (p : Pf Γ (typedParts τ' i' x' a') 24) :
    Pf Γ (typedParts τ i x a) 12000 := by
  obtain ⟨et,ei,ex',ea⟩ := l.compare r E
  let src : Fin 4 → Fin n := Fin.cases τ' (three i' x' a')
  let dst : Fin 4 → Fin n := Fin.cases τ (three i x a)
  have h : ∀ j, Pf Γ (.eq (src j) (dst j)) 2048 :=
    Fin.cases et (Fin.cases ei (Fin.cases ex' (Fin.cases ea (fun k => k.elim0))))
  have z := partsSize (0 : Fin 4) 1 2 3
  have u := E.substitute _ (z.trans (by decide)) src dst h
  rw [renParts,renParts] at u
  exact pad (ap u p) (by omega)

end Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five.Mixing
end
