import Q5Bounds.Q5.Lower.Frontend.CodeSiteBoundedNameUse
import Q5Bounds.Q5.Lower.Frontend.ForcingChoiceCost

/-! # The two bounded tables for the Choice selector -/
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
open CodeInduction.ForcedFinish
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d h : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m} {Ω : List (HF.Formula 1)}
  {W κ L b M U x y c p : Fin n} {q : HF.Formula n}
open Measure.Pinned (targetSite)
open Prepared.Bearing.HeadSite (expanded)
open Atoms.EqLogic (activeDepth)
variable {α : Fin 19 → Fin n} {s r t z u v a j : Fin n}

open Force (tr valid edge carryValid carryEdge carryTr N)
open Atoms.EqLogic (eqAt memAt active carryEq)
open Foundation (carryMem)

namespace Transversal
open Source.Forcing.Realize.Selector (indexF selectorF indexDepth selectorDepth)
open Q5Bounds.Choice.SetForcing.Atomic (five mapFive)
variable {A S σ C R θ J : Fin n}

def selection : BoundedName.Test 5 :=
  ⟨selectorF,by decide,selectorDepth.trans (by decide)⟩

def possible : BoundedName.Test 6 :=
  ⟨indexF,by decide,indexDepth.trans (by decide)⟩

def selectionSlots (A S σ C R : Fin n) := five A S σ C R

def indexSlots (x p S σ C R : Fin n) : Fin 6 → Fin n :=
  Fin.cases x (five p S σ C R)

theorem selectionMap (f : Fin n → Fin m) :
    f ∘ selectionSlots A S σ C R = selectionSlots (f A) (f S) (f σ) (f C) (f R) :=
  mapFive ..

theorem indexMap (f : Fin n → Fin m) :
    f ∘ indexSlots x p S σ C R = indexSlots (f x) (f p) (f S) (f σ) (f C) (f R) := by
  apply funext
  refine Fin.cases rfl ?_
  intro i
  exact congrFun (mapFive f p S σ C R) i

theorem withPossible (e : Force.extend α (expanded (target (site Ω))) Γ)
    (paid : closedAtInput possible.rule.sentence ∈ Ω)
    (x p S σ C R : Fin n)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ z, BoundedName.Table Δ possible (indexSlots (f x) (f p) (f S) (f σ) (f C) (f R)) (f σ) z →
      Pf Δ .bot d) : Pf Γ .bot (d+96) := by
  refine BoundedName.withTable (P:=possible) (BoundedName.receipt e paid) List.mem_cons_self
    (indexSlots x p S σ C R) σ ?_
  intro m Δ f i z t
  rw [indexMap] at t
  exact go i z t

theorem withSelection (e : Force.extend α (expanded (target (site Ω))) Γ)
    (paid : closedAtInput selection.rule.sentence ∈ Ω)
    (u : Universe Γ α U W M) (s : Union.Stage Γ α A θ J)
    (S σ C R : Fin n)
    (legal : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ z, BoundedName.Table Δ selection (selectionSlots (f A) (f S) (f σ) (f C) (f R)) (f J) z →
        Live.Rows Δ (targetSite (f ∘ α)) z)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ z, Inside Δ (targetSite (f ∘ α)) (f (α 12)) z (2^243) →
        BoundedName.Table Δ selection (selectionSlots (f A) (f S) (f σ) (f C) (f R)) (f J) z →
          Pf Δ .bot d) :
    Pf Γ .bot (d+96) := by
  refine BoundedName.withName selection (selectionSlots A S σ C R) e paid u s ?_ ?_
  · intro m Δ f i z t
    rw [selectionMap] at t
    exact legal i z t
  · intro m Δ f i z inside t
    rw [selectionMap] at t
    exact go i z inside t

end Transversal
end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing
end
