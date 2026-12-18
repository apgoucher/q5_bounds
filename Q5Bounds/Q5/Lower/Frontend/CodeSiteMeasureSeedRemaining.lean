import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureSeedFrame
import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureRegression

/-! # Finishing the trace tests from their transferred data

Two dense transfer statements and the nine listed tests remain after
the seed, its restriction and the zero row have been constructed.
-/
set_option pp.maxSteps 1100
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open Superhuge (bijective subset both)
open GraphKit (depth depth_and depth_ex depth_rename)
open Measure.Pinned (targetSite validAt)
open Force (Pf T Site tr named carry pad comp Bundle)
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {α : Fin 19 → Fin n} {f : Fin n → Fin m} {w : Site n}
  {p J j l u s x y i z W M L H B k : Fin n}
  {ps : List (HF.Formula 5)} {t : Fin 6 → Fin n}

variable {S : Fin n} {ρ : Fin 7 → Fin n}

attribute [local irreducible] Force.tr

structure Residue (Γ : List (HF.Formula n)) (α : Fin 19 → Fin n)
    (ρ : Fin 7 → Fin n) : Prop where
  images : DenseImages Γ (targetSite α) (α 13) ρ
  regression : DenseRegression Γ (targetSite α) (α 13) ρ
  others : Bundle Γ (targetSite α) (α 13) ρ other (320*T+11840)

def Remaining (ps : List (HF.Formula 5)) : Prop :=
  ∀ {n} {Γ : List (HF.Formula n)} {α : Fin 19 → Fin n} {W M L H t ρ j S u},
    TraceFrame ps Γ α W M L H t ρ j S u → Residue Γ α ρ

theorem TraceFrame.tests (a : TraceFrame ps Γ α W M L H t ρ j S u)
    (r : Residue Γ α ρ) : Tests Γ α ρ j :=
  ⟨a.witness.bij,a.witness.sub,a.witness.ord,a.function,a.zero,r.images,
    a.frame.regressionAt a.function r.regression,r.others⟩

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
end
