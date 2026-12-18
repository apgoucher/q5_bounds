import Q5Bounds.Q5.Lower.Frontend.CodeJointSymmetryLiftBase

/-! # Introducing and using the five binders of a side -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Symmetry.Image
open Q5Bounds.Q5.Lower
open Q5Bounds.Choice.SetForcing.Certificate (tripleF belowF)
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force (Pf Site get ap pad carry comp addContext carryValid T K)
open Decide
open Atoms.EqLogic (carryActive)
open Atoms.Equation (side openOne)
open Order.Compose (Goal Hit done)
open GraphKit (depth)
open SetArithmetic (rename)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {w : Site n} {p q x y a b B M g G F H : Fin n}
    {l l' r r' u u' v v' s s' J : Fin n}

namespace Lift

theorem join (i : Pf Γ (lower w s r) d) (j : Pf Γ (Atoms.EqLogic.active w s v y) e)
    (t : Pf Γ (tripleF g s u v) e) :
    Pf Γ (reply w g r u y) (max d (e+36)+36) := by
  have z : Goal Γ (reply w g r u y) (max d (e+36)+36) := by
    apply Goal.witness s
    change Goal Γ (andF (lower w s r) (ex (andF (Atoms.EqLogic.active (w.map Fin.succ) s.succ 0 y.succ)
      (tripleF g.succ s.succ u.succ 0)))) _
    apply (done i).leftRight
    apply Goal.witness v
    exact ((done j).leftRight (done t)).raise (by omega)
  exact z ((replySize ..).trans (by decide))

theorem ask (h : Pf Γ (side w g p x y) 600) (i : Pf Γ (lower w l p) 512)
    (j : Pf Γ (Atoms.EqLogic.active w l u x) 512) (k : Pf Γ (lower w r l) 512) :
    Pf Γ (reply w g r u y) 609 := by
  have a := Hit.mk h ((Atoms.Equation.sideDepth ..).trans (by decide))
  have b := (a.atSlot l).ap i
  have c := (b.atSlot u).ap j
  exact ((c.atSlot r).ap k).pf

theorem introduce
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ l u r, Pf Δ (lower (w.map f) l (f p)) 0 → Pf Δ (Atoms.EqLogic.active (w.map f) l u (f x)) 0 →
        Pf Δ (lower (w.map f) r l) 0 → Pf Δ (reply (w.map f) (f g) r u (f y)) d) :
    Pf Γ (side w g p x y) (d+18) := by
  let A := Atoms.Equation.first w p
  let C := Atoms.Equation.leftChild w x
  let D := Atoms.Equation.second w
  have i := Order.added A Γ
  have j := Order.added C (A :: Γ.map (rename Fin.succ))
  have k := Order.added D (C :: (A :: Γ.map (rename Fin.succ)).map (rename Fin.succ))
  have h := go (comp i (comp j k)) 2 1 0 (get (.tail _ (.tail _ List.mem_cons_self)))
    (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  have z : Goal Γ (side w g p x y) (d+18) := by
    apply Goal.all
    apply Goal.imp
    apply Goal.all
    apply Goal.imp
    apply Goal.all
    apply Goal.imp
    exact done h
  exact z ((Atoms.Equation.sideDepth ..).trans (by decide))

end Lift
end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Symmetry.Image
end
