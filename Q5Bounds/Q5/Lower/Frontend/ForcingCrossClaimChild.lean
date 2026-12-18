import Q5Bounds.Q5.Lower.Frontend.ForcingCrossClaim

/-! # Applying the predecessor assertion to a named child -/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Order.Compose.Joint.Ordinals
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open GraphKit (depth depth_rename depth_and depth_ex)
open Force (Pf K get ap pad carry comp T)
open SetArithmetic (rename two three)
open private Line.rename_and Line.rename_ex Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open GraphKit.Orders (stepF regularF coordinateF inLevelF cutF dep_step
  dep_coord dep_cut dep_raw dep_in dep_triple dep_con dep_fire relationF dep_relation
  edgeF carrierF dep_edge dep_set)
open Prepared.Bearing.HeadSite
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {x y z u v w g s t r a b c i j : Fin n} {f : Fin n → Fin m}
variable {α : Fin 19 → Fin n} {Ω : List (HF.Formula 1)} {R S : Fin n}
open private shortCut from Q5Bounds.Q5.Lower.Frontend.ForcingJointUnion
open Atoms.EqLogic (eqAt memAt carryEq carryActive)
open Atoms.Mem (found link moveFound)
open Force (N Site)
open Measure.Pinned (sourceSite targetSite)
open GraphKit.NameTests (nameSet)
variable {A E : Site n} {p q : Fin n}

namespace Literal

open Foundation.Chain (eval box)
open Atoms.EqLogic (renEq active Side)
open Line.Ground (beforeF)
open Foundation.Chain (viaActive carryEval)
attribute [local irreducible] Force.tr

theorem Scope.activeName (s : Scope Γ Ω α R S y)
    (act : Pf Γ (Atoms.EqLogic.active A p z y) T) :
    Pf Γ (.mem z S) (2*T) := by
  let P := HF.Formula.mem y S
  let Q := Atoms.EqLogic.active A p z y
  let Ξ := Q :: P :: Γ
  have i : Force.extend id Γ Ξ := comp (push Γ P) (push _ Q)
  have h := carry s.introHead (heights Ω).1
  rw [renReg] at h
  have reg : Hit Γ (regularF (α 9)) 896 := ⟨h,small (regDepth ..)⟩
  rw [regularF,GraphKit.Orders.regular,Line.rename_and] at reg
  let w : Site n := ⟨A.carrier,A.order,S⟩
  have t := Decide.NameChild.ofActive (w:=w) (p:=p) (x:=y) (y:=z)
    ((atSetup Ω).ground.map (comp s.introHead i)) (extra Q (extra P reg.left.pf))
    (extra Q (extra P s.names)) (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  have u := shortCut (extra P act) t (small (Atoms.EqLogic.activeDepth ..))
    (of_decide_eq_true rfl) (by decide)
  exact pad (shortCut s.ny u (of_decide_eq_true rfl) (of_decide_eq_true rfl) (by decide)) (by decide)

abbrev priorAt (α : Fin 19 → Fin n) (R S x : Fin n) :=
  eval (beforeF (box (box P))) (params α R S) x

theorem priorMap (j : Force.extend f Γ Δ) (h : Pf Γ (priorAt α R S x) d) :
    Pf Δ (priorAt (f ∘ α) (f R) (f S) (f x)) d := by
  have u := carryEval j h
  rw [paramsMap] at u
  exact u

theorem evalMap (j : Force.extend f Γ Δ) (h : Pf Γ (eval P (params α R S) x) d) :
    Pf Δ (eval P (params (f ∘ α) (f R) (f S)) (f x)) d := by
  have u := carryEval j h
  rw [paramsMap] at u
  exact u

theorem predecessor (s : Scope Γ Ω α R S x) (ih : Pf Γ (priorAt α R S x) 0)
    (act : Pf Γ (Atoms.EqLogic.active A p z x) 0) : Pf Γ (eval P (params α R S) z) T :=
  pad (viaActive ((atSetup Ω).ground.map s.introHead).equality
    (smallP.trans (by decide)) ih act) (by decide)

theorem childrenOfP (s : Scope Γ Ω α R S y)
    (nx : Pf Γ (.mem x S) (2*T))
    (h : Pf Γ (eval P (params α R S) x) T) : Children Γ α R S x y := by
  constructor
  · intro m Δ f j p c z pt act eq
    have b := s.map j
    have k := specializeP (x:=f x) (z:=z) b.introHead (evalMap j h)
      (carry j nx) (b.activeName act) pt
    exact pad (ap k.left.pf eq) (by decide)
  · intro m Δ f j p c z pt act eq
    have b := s.map j
    have k := specializeP (x:=f x) (z:=z) b.introHead (evalMap j h)
      (carry j nx) (b.activeName act) pt
    exact pad (ap k.right.pf eq) (by decide)

theorem forwardChildren (u₀ : Scope Γ Ω α R S x) (v₀ : Scope Γ Ω α R S y)
    (ih : Pf Γ (priorAt α R S x) 0) (act : Pf Γ (Atoms.EqLogic.active A p u x) 0) :
    Children Γ α R S u y :=
  childrenOfP v₀ (u₀.activeName (pad act (by decide))) (predecessor u₀ ih act)

end Literal
end Q5Bounds.Frontend.SetProof.Order.Compose.Joint.Ordinals
end
