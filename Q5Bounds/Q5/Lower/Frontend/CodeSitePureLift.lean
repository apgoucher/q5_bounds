import Q5Bounds.Q5.Lower.Frontend.CodeSitePureExt
import Q5Bounds.Q5.Lower.Frontend.CodeSitePurePower
import Q5Bounds.Q5.Lower.Frontend.CodeSitePureInfinity
import Q5Bounds.Q5.Lower.Frontend.CodeForcedUniqueExt

/-! # Transport the small deductions through forcing -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two)
open GraphKit (depth depth_and depth_ex depth_rename)
open Order.Compose (Hit Goal done level)
open Force (Pf K T Site named get ap pad carry comp)
open Decide
open Decide.CheckSeparation (describe takeTest useFilter carryDescription)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d h : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m} {Ω : List (HF.Formula 1)}
  {W κ L b M U x y c p : Fin n} {q : HF.Formula n}

open Prepared.Tag
open Prepared.Bearing.HeadSite (expanded)
open Measure.Pinned (targetSite)
open Force (Bundle tr)
open private Line.downF Line.powersF Line.commonF Line.omegaF
  from Q5Bounds.Q5.Lower.Frontend.CodeRegion

open private live from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankBoundary
open private basis from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankDown
open private Force.trRename from Q5Bounds.Q5.Lower.Frontend.CodeSetForceProof
variable {α : Fin 19 → Fin n} {P : HF.Formula 1} {a : PureZFCore.Axiom}

theorem Universe.closure (u : Universe Γ α U W M) : NameClosure Γ (targetSite α) := by
  intro l Λ g e r y z _ i j
  exact pad (live (u.data.map e) i j) (by decide)

attribute [local irreducible] Force.tr

theorem ambientExtension (Ω : List (HF.Formula 1)) : Component Ω Core.ambientExt := by
  intro n Γ α e U W M u
  rw [Core.ambientExt,Force.trRename]
  have eq : (fun _ : Fin 1 => U) ∘ Fin.elim0 = (Fin.elim0 : Fin 0 → Fin n) := funext fun i => i.elim0
  rw [eq]
  exact pad (ForcedUnique.ext (basis e) u.closure (α 13)) (by decide)

def Ambient (Ω : List (HF.Formula 1)) (P : HF.Formula 1) : Prop :=
  ∀ {n} {Γ : List (HF.Formula n)} {α : Fin 19 → Fin n},
    Force.extend α (expanded (target (site Ω))) Γ →
    ∀ {U W M}, Universe Γ α U W M →
    Pf Γ (tr (targetSite α) (α 13) (fun _ => U) P) (2^252+36)

theorem Core.liftAmbient (der : Core.Deduces P a) (sm : depth P ≤ 200)
    (h : Ambient Ω P) : Test Ω (closedAt (PureZFCore.sentence a)) := by
  intro n Γ α e U W M u
  have go : Bundle.Ready Γ (targetSite α) (α 13) (fun _ => U) [Line.downF,P] (2^252+36) := by
    refine ⟨⟨fun p i => ?_⟩,Measure.Pinned.validAt e,fun _ => pad u.name (by decide)⟩
    rcases List.mem_cons.mp i with rfl | i
    · exact pad (transitivePart Ω e u) (by decide)
    obtain rfl := List.mem_singleton.mp i
    exact h e u
  have sizes : ∀ p ∈ [Line.downF,P], depth p ≤ 2^220 := by
    intro p i
    rcases List.mem_cons.mp i with rfl | i
    · decide
    obtain rfl := List.mem_singleton.mp i
    exact sm.trans (by decide)
  exact pad (go.force der (by decide) sizes (basis e).order (by decide)) (by decide)

theorem Core.lift (der : Core.Deduces P a) (sm : depth P ≤ 200)
    (h : Component Ω P) : Test Ω (closedAt (PureZFCore.sentence a)) := by
  apply Core.liftAmbient der sm
  intro n Γ α e U W M u
  exact pad (h e u) (by decide)

theorem infinity (h : Component Ω Line.omegaF) :
    Test Ω (closedAt (PureZFCore.sentence .infinity)) :=
  Core.lift Core.infinity (by decide +kernel) h

theorem extensionality (Ω : List (HF.Formula 1)) :
    Test Ω (closedAt (PureZFCore.sentence .extensionality)) :=
  Core.lift Core.ext (by decide +kernel) (ambientExtension Ω)

theorem powerSet (h : Component Ω Line.powersF) :
    Test Ω (closedAt (PureZFCore.sentence .powerSet)) :=
  Core.lift Core.power (by decide +kernel) h

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing
end
