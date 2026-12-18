import Q5Bounds.Q5.Lower.Frontend.CodeJointSymmetryImage
import Q5Bounds.Q5.Lower.Frontend.CodeJointSymmetryGood

/-! # Transporting a single side of an equality test

The two sides of a certificate use the same condition graph F and
name graph H. The order of the name arguments changes on the second
side. No symmetry property of the source certificate is needed. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Symmetry.Image
open Q5Bounds.Q5.Lower
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force Decide
open Atoms.Equation (cert good side sides)
open GraphKit (depth)
open SetArithmetic (rename)
variable {n m r : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {w : Site n} {p q x y a b B M g G F H : Fin n}

/-- Local transport at one triple. The source graph may have arbitrary
other entries. Both endpoints and the current condition move by their
own graphs, and the new certificate is the actual separated image. -/
def Side (Γ : List (HF.Formula n)) (w : Site n) (M F H : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ g G p x y q a b, Pf Δ (describe (f M) g (f F) (f H) G) 0 →
    Pf Δ (entry (f F) p q) (2^220) → Pf Δ (entry (f H) x a) (2^220) →
    Pf Δ (entry (f H) y b) (2^220) → Pf Δ (side (w.map f) g p x y) 600 →
    Pf Δ (side (w.map f) G q a b) (29*T)

theorem Side.map (t : Side Γ w M F H) (i : Force.extend f Γ Δ) :
    Side Δ (w.map f) (f M) (f F) (f H) := fun j => t (comp i j)

theorem Side.twice (t : Side Γ w M F H)
    (img : Pf Γ (describe M g F H G) 0) (ok : Pf Γ (good w g) 24)
    (old : Pf Γ (tripleF g p x y) 512) (cp : Pf Γ (entry F p q) (2^220))
    (cx : Pf Γ (entry H x a) (2^220)) (cy : Pf Γ (entry H y b) (2^220)) :
    Pf Γ (sides w G q a b) (30*T) := by
  have e := Atoms.EqLogic.keep (Γ:=Γ) (Δ:=Γ) fun _ h => h
  have r := Atoms.Equation.applyGood (pad ok (by decide)) old
  have cap := Atoms.Mem.cap (Atoms.Equation.sidesDepth w g p x y) (by decide)
  have l := t e g G p x y q a b img cp cx cy (pad (r.left cap) (by decide))
  have u := t e g G p y x q b a img cp cy cx (pad (r.right cap) (by decide))
  exact pad (l.andI u (Atoms.Mem.cap (Atoms.Equation.sidesDepth w G q a b) (by decide)))
    (by decide)

theorem carried (img : Pf Γ (describe M g F H G) 0) (i : Force.extend f Γ Δ) :
    Pf Δ (describe (f M) (f g) (f F) (f H) (f G)) 0 := by
  rw [← renDescribe]; exact carry i img

theorem renSides (f : Fin n → Fin m) :
    rename f (sides w G p x y) = sides (w.map f) (f G) (f p) (f x) (f y) := rfl

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Symmetry.Image
end
