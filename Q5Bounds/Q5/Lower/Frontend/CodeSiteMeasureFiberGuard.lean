import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureFiberBase
import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureRegressionGuard

/-! # A common condition for the domain, map and index tests -/
set_option pp.maxSteps 1300
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open Measure.Pinned (targetSite)
open Force (Pf T Site tr named edge pad carry comp carryValid carryEdge carryTr)
open Atoms.EqLogic (memAt eqAt carryEq carryActive)
open private Listing.basis from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankDown

variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {ps : List (HF.Formula 5)} {α : Fin 19 → Fin n}
  {S W M L H p q r s a g x y b u j J : Fin n} {t : Fin 6 → Fin n} {ρ : Fin 7 → Fin n}
attribute [local irreducible] Force.tr memAt eqAt
open Measure.Seed (fiberEquation fiberReceipt traceIndex hit fiber)
open Superhuge (subset mapOn notF)
open GraphKit (depth)
open private Force.trRename from Q5Bounds.Q5.Lower.Frontend.CodeSetForceProof

open Measure (Pr ap move take specialize)
open Measure.Seed.Support (Env)
open Q5Bounds.Frontend.SetProof.Order (closed)
variable {i l D z i' g' b' : Fin n}
namespace Fiber

open Force (Bundle)
open private Listing.atomicAt from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankTrans

-- The initial arguments are i,g,a followed by the seven frame slots.
def output : HF.Formula 11 := fiberReceipt 9 10 3 2 1 0
def refusal : HF.Formula 10 := .all (notF output)
def bad : HF.Formula 10 :=
  andF (andF (subset 2 7) (mapOn 1 2 5)) (andF (.mem 0 5) refusal)
def claim : HF.Formula 10 :=
  .imp (subset 2 7) (.imp (mapOn 1 2 5) (.imp (.mem 0 5) (ex output)))

private theorem fromDenial : Pr [notF bad] claim 96 := by
  let Γ : List (HF.Formula 10) := [refusal,.mem 0 5,mapOn 1 2 5,subset 2 7,notF bad]
  have n : Pr Γ refusal 0 := take List.mem_cons_self
  have z : Pr Γ (.mem 0 5) 0 := take (List.get_mem Γ (1 : Fin 5))
  have m : Pr Γ (mapOn 1 2 5) 0 := take (List.get_mem Γ (2 : Fin 5))
  have a : Pr Γ (subset 2 7) 0 := take (List.get_mem Γ (3 : Fin 5))
  have no : Pr Γ (notF bad) 0 := take (List.get_mem Γ (4 : Fin 5))
  have fail := ap no ((a.andI m (by decide +kernel)).andI
    (z.andI n (by decide +kernel)) (by decide +kernel))
  exact fail.impI.impI.impI.impI.enlarge (by decide +kernel) (by decide)

theorem fromDenialAt {w : Site n} {σ : Fin 10 → Fin n}
    (laws : Force.Laws Γ w) (v : Pf Γ (Force.valid w p) T)
    (live : ∀ i, Pf Γ (named w (σ i)) T)
    (denial : Pf Γ (tr w p σ (notF bad)) (319*T)) :
    Pf Γ (tr w p σ claim) (320*T) := by
  have env : Bundle.Ready Γ w p σ [notF bad] (319*T) :=
    ⟨⟨fun _ i => by obtain rfl := List.mem_singleton.mp i; exact denial⟩,v,live⟩
  exact pad (env.force fromDenial le_rfl
    (fun _ i => by obtain rfl := List.mem_singleton.mp i; decide +kernel) laws (by decide))
    (by decide)

theorem parts {w : Site n} {σ : Fin 10 → Fin n} (laws : Force.Laws Γ w)
    (v : Pf Γ (Force.valid w p) T) (live : ∀ i, Pf Γ (named w (σ i)) T)
    (badAt : Pf Γ (tr w p σ bad) 512) :
    Pf Γ (tr w p (two (σ 2) (σ 7)) (subset 0 1)) (2*T+2000) ∧
    Pf Γ (tr w p (three (σ 1) (σ 2) (σ 5)) (mapOn 0 1 2)) (2*T+2000) ∧
    Pf Γ (memAt w p (σ 0) (σ 5)) (2*T+2000) ∧
    Pf Γ (tr w p σ refusal) (2*T+2000) := by
  have env : Bundle.Ready Γ w p σ [bad] (2*T) :=
    ⟨⟨fun _ i => by obtain rfl := List.mem_singleton.mp i; exact pad badAt (by decide)⟩,v,live⟩
  have grab {u : HF.Formula 10} (a : Pr [bad] u 48) : Pf Γ (tr w p σ u) (2*T+2000) := by
    exact pad (env.force a le_rfl
      (fun _ i => by obtain rfl := List.mem_singleton.mp i; decide +kernel) laws le_rfl) (by decide)
  have t : Pr [bad] bad 0 := take List.mem_cons_self
  unfold bad at t
  have l := t.left (by decide +kernel)
  have r := t.right (by decide +kernel)
  have ad := grab (l.left (by decide +kernel))
  have gm := grab (l.right (by decide +kernel))
  have il := grab (r.left (by decide +kernel))
  have no := grab (r.right (by decide +kernel))
  rw [show subset (2 : Fin 10) 7 = rename (two 2 7) (subset 0 1) from rfl,
    Force.trRename,SetArithmetic.two_map] at ad
  rw [show mapOn (1 : Fin 10) 2 5 = rename (three 1 2 5) (mapOn 0 1 2) from rfl,
    Force.trRename,SetArithmetic.three_map] at gm
  rw [Listing.atomicAt] at il
  exact ⟨ad,gm,il,no⟩

end Fiber
end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
end
