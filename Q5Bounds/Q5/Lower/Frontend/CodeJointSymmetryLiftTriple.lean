import Q5Bounds.Q5.Lower.Frontend.CodeJointSymmetryLiftGraph

/-! # Transport of the response triple

The condition and right child move forward. The left child was
introduced during the challenge, so its available entry points
back to the source. Reverse only that entry in the triple proof. -/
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

theorem triple (t : Data Γ w B M F H g G) (h : Pf Γ (tripleF g s u v) 24)
    (cp : Pf Γ (entry F s s') 0) (cx : Pf Γ (entry H u' u) 0)
    (cy : Pf Γ (entry H v v') 0) : Pf Γ (tripleF G s' u' v') (U+12) := by
  have k := Laws.here t.laws
  have a := (k.conditions.ends (pad cp (by decide))).2
  have b := (k.names.ends (pad cx (by decide))).1
  have c := (k.names.ends (pad cy (by decide))).2
  have d := k.names.back (pad cx (by decide))
  refine short (e:=U+9) d (of_decide_eq_true rfl) (of_decide_eq_true rfl) ?_
  intro Δ i e
  refine short (e:=U+6) (carry i a) (of_decide_eq_true rfl) (of_decide_eq_true rfl) ?_
  intro Θ j z
  have ij := comp i j
  refine short (e:=U+3) (carry ij b) (of_decide_eq_true rfl) (of_decide_eq_true rfl) ?_
  intro Ξ l m
  have ijl := comp ij l
  refine short (e:=U) (carry ijl c) (of_decide_eq_true rfl) (of_decide_eq_true rfl) ?_
  intro Λ r n'
  have f := comp ijl r
  have setup := t.setup.map f
  refine pad (codes (p:=s') (x:=u') (y:=v') (X:=tripleF G s' u' v') setup.frame
    setup.pair setup.zero (pad (carry (comp l r) z) (by decide))
    (pad (carry r m) (by decide)) (pad n' (by decide)) (of_decide_eq_true rfl) ?_) (by decide)
  intro m' Ω φ p k z inner outer low
  rw [Order.Compose.renTriple]
  have fp := comp f p
  exact push (carried t.img fp) (carry fp h) (pad (carry fp cp) (by decide))
    (pad (carry (comp (comp (comp j l) r) p) e) (by decide))
    (pad (carry fp cy) (by decide)) inner outer low

end Lift
end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Symmetry.Image
end
