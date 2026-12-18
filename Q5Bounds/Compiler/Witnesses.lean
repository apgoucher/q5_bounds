import Q5Bounds.Compiler.Allocation

/-! The witness slot stays open while the retained environment moves.
Both copies of the original evidence can be used by the child. -/
namespace LaverWA0.MoveLive.Source

open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder CutoffCompactness ScopeCalculus
open MoveEntryOwner (Tuple Within Obj rename env)
open MovePullFunding (Base)
open MoveLiveNest (guardAt IsSmallAt)
open ScopeSupportFibres (Position)

local notation "tab" => Q5Bounds.tables

variable {F A : Ctx} {K : Book F} {Γ : Assumptions F} {c : Raw F}
    {m V : Nat} {s : Base m V} {z : Position m} {σ : Tuple m F}

def ClearArgs (ρ : Actual A F) : Prop := ∀ {i} (j : Variable A i), valueTerm (ρ j) = true

def arguments (ρ : Actual A F) (σ : Tuple m F) : Tuple m A :=
  fun j => (ρ j).eval (dataEnv (empty m) σ)

theorem arguments_move (ρ : Actual A F) (ok : ClearArgs ρ) (σ : Tuple m F) (fs : List Nat) :
    Eq (α := Tuple m A) (arguments ρ ((space m F).act fs σ)) ((space m A).act fs (arguments ρ σ)) := by
  funext i j
  exact (arg m (ρ j) (ok j)).commute fs σ

theorem read_inst (p : Form A) (ρ : Actual A F) (ok : ClearArgs ρ) (σ : Tuple m F) :
    Conv tab (read (inst p ρ) (empty m) σ) (read p (empty m) (arguments ρ σ)) :=
  read_subst tab p (.free_map ρ) ⟨fun _ => rfl,ok⟩ (Env.ext (fun _ => rfl) (fun _ => rfl))

theorem read_next (p : Form (.raw::A)) (ρ : Actual A F) (ok : ClearArgs ρ)
    (σ : Tuple m F) (y : Obj m) :
    Conv tab (read (pullNext p ρ) (empty m) (cons y σ))
      (read p (empty m) (cons y (arguments ρ σ))) := by
  apply read_subst tab p (.free_map (VariableSubstitution.liftFree Kind.raw ρ))
  · refine ⟨fun _ => rfl,?_⟩
    intro i j
    cases j with
    | here => rfl
    | there k => exact clearLift _ (ok k) Kind.raw
  · have e : dataEnv (empty m) (cons y σ) =
        (dataEnv (empty m) σ).pushFree (sort := Kind.raw) (show (dataModel m).Carrier .raw from y) :=
      Env.ext (fun _ => rfl) (fun j => by cases j <;> rfl)
    refine Env.ext (fun _ => rfl) ?_
    intro i j
    cases j with
    | here => rfl
    | there k =>
      change ((ρ k).weakenFree Kind.raw).eval (dataEnv (empty m) (cons y σ)) = _
      rw [e,FirstOrder.Term.eval_weakenFree]
      rfl

/-- Localisation certifies every parameter at the guard itself.
The witness hole and arbitrary classes in the outer scope are excluded. -/
theorem anchoredLive {ρ : Actual A F} (anchor : Anchored K c ρ) (book : BookAt K σ s)
    (hit : guardAt V (raw σ c) = some z) : (env tab m A).live (arguments ρ σ) z := by
  suffices ∀ {i : Kind} (a : Expr F i), Localized K c a →
      Within z (a.eval (dataEnv (empty m) σ)) from fun {_} j => this (ρ j) (anchor j)
  intro i a loc
  cases loc with
  | number n => rw [number_eval]; trivial
  | marked a h =>
    have small : IsSmallAt V (raw σ a) (raw σ c) := localFact book h
    exact (MoveLiveNest.small_iff hit).mp small

end LaverWA0.MoveLive.Source
