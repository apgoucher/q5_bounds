import Q5Bounds.Q5.Lower.Frontend.CodeDecideLogic
import Q5Bounds.Q5.Lower.Frontend.CodeForceMember

/-! # Short atomic substitutions in the numeral decision proof -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Decide
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Q5Bounds.Choice.SetForcing
open Superhuge.GroundTransfer
open SetArithmetic (rename two three)
open GraphKit (depth depth_rename depth_and depth_ex)
open Atoms.EqLogic (memAt eqAt carryActive carryEq)
open Force

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {w : Site n} {p x t y a U z q : Fin n} {f : Fin n → Fin m}

open Atoms.EqLogic (eqDepth activeDepth keep)
open Atoms.Mem (memDepth)
abbrev H : Nat := 2^246

theorem transport {h : Nat} (A : Foundation.Data Γ w) (v : Pf Γ (valid w p) 512)
    (xy : Pf Γ (eqAt w p x y) d) (zt : Pf Γ (eqAt w p z t) e)
    (xz : Pf Γ (memAt w p x z) h) :
    Pf Γ (memAt w p y t) (max (max d e) (max h T) + 650) := by
  let D := memAt w p x z :: eqAt w p z t :: eqAt w p x y :: Γ
  have i : Force.extend id Γ D := keep fun _ g => .tail _ (.tail _ (.tail _ g))
  have b : Pf D (memAt w p y t) (T+630) :=
    (A.map i).member (carryValid i v) (get (.tail _ (.tail _ List.mem_cons_self)))
      (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  apply (((b.impI.impI.impI.mp xy).mp zt).mp xz).enlarge _ (by omega)
  have r := eqDepth w p x y
  have s := eqDepth w p z t
  have u : depth (memAt w p x z) ≤ 86 := memDepth ..
  have j : depth (memAt w p y t) ≤ 86 := memDepth ..
  simp only [price,depth,K]; omega

set_option maxHeartbeats 500000 in
theorem childMember (A : Foundation.Data Γ w) (v : Pf Γ (valid w p) 512)
    (c : Pf Γ (Atoms.EqLogic.active w p x y) d) :
    Pf Γ (memAt w p x y) (max d T + 24) := by
  let D := Atoms.EqLogic.active w p x y :: eqAt w p y y :: Γ
  have i : Force.extend id Γ D := keep fun _ g => .tail _ (.tail _ g)
  have a : Foundation.Data D w := A.map i
  have v' : Pf D (valid w p) 512 := carryValid i v
  have l := self a.order (pad v' (by decide))
  have h : Pf D (eqAt w p y y) 512 := get (.tail _ List.mem_cons_self)
  have g : Pf D (Atoms.EqLogic.active w p x y) 512 := get List.mem_cons_self
  have b := Foundation.includeChild a v' v' l h g
  have b' : Pf Γ ((eqAt w p y y).imp ((Atoms.EqLogic.active w p x y).imp
      (memAt w p x y))) (T+14) := by
    apply b.impI.impI.enlarge _ (by omega)
    have r := eqDepth w p y y
    have s := activeDepth w p x y
    have u : depth (memAt w p x y) ≤ 86 := memDepth ..
    simp only [price,depth,K]; omega
  exact pad (ap (ap b' (ap (A.here.refl p y) v)) c) (by unfold T; omega)

theorem assignChild (A : Foundation.Data Γ w) (v : Pf Γ (valid w p) 512)
    (c : Pf Γ (Atoms.EqLogic.active w p y z) H) (eq : Pf Γ (eqAt w p x y) d) :
    Pf Γ (memAt w p x z) (max d H + 700) := by
  let D := eqAt w p x y :: Γ
  have i := addContext Γ (eqAt w p x y)
  have b : Pf D (eqAt w p y x) T := (A.map i).symmetry (carryValid i v)
    (get List.mem_cons_self)
  have m : Pf Γ (eqAt w p y x) (max d T+4) := by
    apply (eq.cut b).enlarge _ (by omega)
    have r := eqDepth w p x y
    have s := eqDepth w p y x
    simp only [price,depth,K]; omega
  exact pad (transport A v m (ap (A.here.refl p z) v) (childMember A v c))
    (by unfold H T; omega)

end Q5Bounds.Frontend.SetProof.Decide
end
