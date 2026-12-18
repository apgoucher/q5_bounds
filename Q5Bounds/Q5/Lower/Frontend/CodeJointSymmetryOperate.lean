import Q5Bounds.Q5.Lower.Frontend.CodeJointSymmetryVisit

/-! # Recovering the local action from the graph laws

Cut the three forward entries before transporting an active child.
The same graph laws lift lower conditions and names by a separate
existential lookup for each operand. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Symmetry.Image
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force Decide
open GraphKit (depth_rename depth_ex)
open GraphKit (depth)
open SetArithmetic (rename)
variable {n m r : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {w : Site n} {p q x y a b t u J B M g G F H : Fin n}
    {σ τ : Fin r → Fin n}
variable {d e : Nat} {X P : HF.Formula n}

theorem transportChild (h : Laws Γ w M F H)
    (cp : Swap Γ M F p q) (cx : Swap Γ M H x a) (cy : Swap Γ M H y b)
    (vp : Pf Γ (Force.valid w p) 512) (vq : Pf Γ (Force.valid w q) 512) :
    Pf Γ ((Atoms.EqLogic.active w p x y).imp (Atoms.EqLogic.active w q a b)) (32*T) := by
  have l := Atoms.EqLogic.activeDepth w p x y
  have r := Atoms.EqLogic.activeDepth w q a b
  let A := Atoms.EqLogic.active w p x y
  let Z := Atoms.EqLogic.active w q a b
  have s : depth Z ≤ 40000 := r.trans (by decide)
  have i := addContext Γ A
  have h' : Pf (A :: Γ) A 512 := get List.mem_cons_self
  have u : Pf (A :: Γ) Z (2^230+9) := by
    apply retain (d:=2^230+6) (cp.map i).forward (of_decide_eq_true rfl) s (by decide)
    intro Δ j p'
    have e := comp i j
    apply retain (d:=2^230+3) (cx.map e).forward (of_decide_eq_true rfl) s (by decide)
    intro Θ k x'
    apply retain (d:=2^230) (cy.map (comp e k)).forward (of_decide_eq_true rfl) s (by decide)
    intro Λ g y'
    have z := comp k g
    have u := comp j z
    have v := comp i u
    exact (h v).active (carry z p') (carry g x') y' (carryValid v vp) (carryValid v vq)
      (Atoms.EqLogic.carryActive u h')
  apply u.impI.enlarge _ (by decide)
  simp only [K,price,A,Z,depth]; omega

theorem operate (h : Laws Γ w M F H) (lift : Side Γ w M F H) :
    Action Γ w M F H where
  side := lift
  child := by
    intro m Δ f i p q x a y b cp cx cy vp vq
    exact transportChild (Laws.map h i) cp cx cy vp vq
  below := by
    intro m d Δ f i p q t cp _ _ vt tq X s l go
    exact visitBelow (Laws.map h i) cp vt tq s l go
  name := by
    intro m d Δ f i y vy X s l go
    exact visitName (Laws.map h i) vy s l go

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Symmetry.Image
end
