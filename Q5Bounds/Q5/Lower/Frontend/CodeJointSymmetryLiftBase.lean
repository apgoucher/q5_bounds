import Q5Bounds.Q5.Lower.Frontend.CodeJointSymmetryKit

/-! # Three challenges and a response in one certificate side

The three universal slots carry a refinement, a child and a further
refinement. After the two existential slots the child is at 3, and
the final condition and matching child are at 1 and 0. -/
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

abbrev U := 2^230

abbrev lower (w : Site n) (l p : Fin n) := belowF l p w.carrier w.order

def reply (w : Site n) (g r u y : Fin n) :=
  ex (andF (lower (w.map Fin.succ) 0 r.succ)
    (ex (andF (Atoms.EqLogic.active ((w.map Fin.succ).map Fin.succ) 1 0 y.succ.succ)
      (tripleF g.succ.succ 1 u.succ.succ 0))))

theorem renReply (f : Fin n → Fin m) :
    rename f (reply w g r u y) = reply (w.map f) (f g) (f r) (f u) (f y) := rfl

theorem replySize (w : Site n) (g r u y : Fin n) :
    depth (reply w g r u y) ≤ 100 := of_decide_eq_true rfl

theorem firstValid (i : Pf Γ (lower w l p) d) :
    Pf Γ (Force.valid w l) (d+24) := i.left (of_decide_eq_true rfl)

structure Data (Γ : List (HF.Formula n)) (w : Site n) (B M F H g G : Fin n) : Prop where
  setup : Setup Γ w B M
  laws : Laws Γ w M F H
  img : Pf Γ (describe M g F H G) 0

theorem Data.map (t : Data Γ w B M F H g G) (i : Force.extend f Γ Δ) :
    Data Δ (w.map f) (f B) (f M) (f F) (f H) (f g) (f G) :=
  ⟨t.setup.map i,Laws.map t.laws i,carried t.img i⟩

end Lift
end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Symmetry.Image
end
