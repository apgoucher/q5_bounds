import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureRegionTrace

/-! # Opening all four regression hypotheses at one condition

Use one counterexample to the curried statement, so that downward
transport is only needed from the condition where all its hypotheses
hold to the refinement where the two image witnesses are read.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Measure (Pr take ap move specialize)
open Measure.Seed
open Superhuge (subset mapOn notF)
open SetArithmetic (rename two three)
open GraphKit (depth)
open Force (Pf T Site tr Bundle pad carry comp named)
open private Force.trRename from Q5Bounds.Q5.Lower.Frontend.CodeSetForceProof
attribute [local irreducible] Force.tr

variable {n m d h : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {p q J s a g a' g' : Fin n} {ρ : Fin 7 → Fin n} {f : Fin n → Fin m}

namespace Regression

-- The two fresh slots are g and A, followed by the original seven.
def bad : HF.Formula 9 :=
  andF (andF (subset 1 6) (mapOn 0 1 4)) (andF (regressiveAt 1 0)
    (andF (hit 7 8 1) (notF (seedValue 7 8 0))))

def claim : HF.Formula 9 :=
  .imp (subset 1 6) (.imp (mapOn 0 1 4)
    (.imp (regressiveAt 1 0) (.imp (hit 7 8 1) (seedValue 7 8 0))))

private theorem fromDenial : Pr [notF bad] claim 128 := by
  let Γ : List (HF.Formula 9) :=
    [notF (seedValue 7 8 0),hit 7 8 1,regressiveAt 1 0,mapOn 0 1 4,subset 1 6,notF bad]
  have n : Pr Γ (notF (seedValue 7 8 0)) 0 := take List.mem_cons_self
  have h : Pr Γ (hit 7 8 1) 0 := take (List.get_mem Γ (1 : Fin 6))
  have r : Pr Γ (regressiveAt 1 0) 0 := take (List.get_mem Γ (2 : Fin 6))
  have m : Pr Γ (mapOn 0 1 4) 0 := take (List.get_mem Γ (3 : Fin 6))
  have a : Pr Γ (subset 1 6) 0 := take (List.get_mem Γ (4 : Fin 6))
  have no : Pr Γ (notF bad) 0 := take (List.get_mem Γ (5 : Fin 6))
  have x := a.andI m (by decide +kernel)
  have y := r.andI (h.andI n (by decide +kernel)) (by decide +kernel)
  have fail := ap no (x.andI y (by decide +kernel))
  exact fail.impI.classical.impI.impI.impI.impI.enlarge (by decide +kernel) (by decide)

theorem fromDenialAt {σ : Fin 9 → Fin n}
    (laws : Force.Laws Γ w) (v : Pf Γ (Force.valid w p) T)
    (live : ∀ i, Pf Γ (named w (σ i)) T)
    (denial : Pf Γ (tr w p σ (notF bad)) h) (room : 2*T ≤ h) :
    Pf Γ (tr w p σ claim) (h+2560) := by
  have env : Bundle.Ready Γ w p σ [notF bad] h :=
    ⟨⟨fun _ i => by obtain rfl := List.mem_singleton.mp i; exact denial⟩,v,live⟩
  exact env.force fromDenial le_rfl
    (fun _ i => by obtain rfl := List.mem_singleton.mp i; decide +kernel) laws room

theorem parts {σ : Fin 9 → Fin n} (laws : Force.Laws Γ w)
    (v : Pf Γ (Force.valid w p) T) (live : ∀ i, Pf Γ (named w (σ i)) T)
    (badAt : Pf Γ (tr w p σ bad) 512) :
    Pf Γ (tr w p (two (σ 1) (σ 6)) (subset 0 1)) (3*T) ∧
    Pf Γ (tr w p (three (σ 0) (σ 1) (σ 4)) (mapOn 0 1 2)) (3*T) ∧
    Pf Γ (tr w p (two (σ 1) (σ 0)) (regressiveAt 0 1)) (3*T) ∧
    Pf Γ (tr w p (three (σ 7) (σ 8) (σ 1)) (hit 0 1 2)) (3*T) ∧
    Pf Γ (tr w p (three (σ 7) (σ 8) (σ 0)) (notF (seedValue 0 1 2))) (3*T) := by
  have env : Bundle.Ready Γ w p σ [bad] (2*T) := by
    refine ⟨⟨fun _ i => ?_⟩,v,live⟩
    obtain rfl := List.mem_singleton.mp i
    exact pad badAt (by decide)
  have grab {u : HF.Formula 9} {d : Nat} (a : Pr [bad] u d) (small : d ≤ 72) :
      Pf Γ (tr w p σ u) (3*T) := by
    exact pad (env.force (Measure.pad a small) le_rfl
      (fun _ i => by obtain rfl := List.mem_singleton.mp i; decide +kernel) laws le_rfl) (by decide)
  have t : Pr [bad] bad 0 := take List.mem_cons_self
  unfold bad at t
  have l := t.left (by decide +kernel)
  have r := t.right (by decide +kernel)
  have z := r.right (by decide +kernel)
  have ad := grab (l.left (by decide +kernel)) (by decide)
  have gm := grab (l.right (by decide +kernel)) (by decide)
  have rg := grab (r.left (by decide +kernel)) (by decide)
  have yes := grab (z.left (by decide +kernel)) (by decide)
  have no := grab (z.right (by decide +kernel)) (by decide)
  rw [show subset (1 : Fin 9) 6 = rename (two 1 6) (subset 0 1) from rfl,
    Force.trRename,SetArithmetic.two_map] at ad
  rw [show mapOn (0 : Fin 9) 1 4 = rename (three 0 1 4) (mapOn 0 1 2) from rfl,
    Force.trRename,SetArithmetic.three_map] at gm
  rw [show regressiveAt (1 : Fin 9) 0 = rename (two 1 0) (regressiveAt 0 1) from rfl,
    Force.trRename,SetArithmetic.two_map] at rg
  rw [show hit (7 : Fin 9) 8 1 = rename (three 7 8 1) (hit 0 1 2) from rfl,
    Force.trRename,SetArithmetic.three_map] at yes
  rw [show notF (seedValue (7 : Fin 9) 8 0) =
    rename (three 7 8 0) (notF (seedValue 0 1 2)) from rfl,
    Force.trRename,SetArithmetic.three_map] at no
  exact ⟨ad,gm,rg,yes,no⟩

end Regression
end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
end
