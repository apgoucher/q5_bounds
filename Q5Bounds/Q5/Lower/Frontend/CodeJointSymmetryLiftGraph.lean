import Q5Bounds.Q5.Lower.Frontend.CodeJointActivityRank
import Q5Bounds.Q5.Lower.Frontend.CodeJointSymmetryLiftBase

/-! # Fresh graph entries and transport of a refinement

An active child has low rank by the first-coordinate lemma even
when its parent is unclean. The upper endpoint of a refinement
is used only through the edge and its graph entry. -/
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

theorem short {P Q : HF.Formula n} (i : Pf Γ P d) (sp : depth P ≤ 100)
    (sq : depth Q ≤ 100)
    (go : ∀ {Ξ : List (HF.Formula n)}, Force.extend id Γ Ξ → Pf Ξ P 0 → Pf Ξ Q e) :
    Pf Γ Q (max d e+3) := by
  apply (i.cut (go (addContext Γ P) (get List.mem_cons_self))).enlarge _ (by omega)
  simp only [price,depth,K]; omega

theorem cond (t : Laws Γ w M F H) (v : Pf Γ (Force.valid w p) 512) :
    Pf Γ (ex (entry F.succ p.succ 0)) (U+3) := by
  refine short (e:=U) ((Laws.here t).low v) (of_decide_eq_true rfl)
    (of_decide_eq_true rfl) ?_
  intro Δ i e
  exact (t i).conditions.total (pad e (by decide))

attribute [local irreducible] Atoms.EqLogic.active

theorem child (t : Data Γ w B M F H g G)
    (k : Pf Γ (.mem x M) U) (a : Pf Γ (Atoms.EqLogic.active w l u x) 512) :
    Pf Γ (ex (entry H.succ u.succ 0)) (U+6) := by
  have m := short (e:=2^102) (Q:=.mem u M) k (of_decide_eq_true rfl)
    (of_decide_eq_true rfl) (fun i e => Activity.child (w:=w.map id) (q:=l) (A:=x) (t:=u) (t.setup.frame.map i)
      (pad e (by decide)) (carryActive i a))
  refine short (e:=U) m (of_decide_eq_true rfl) (of_decide_eq_true rfl) ?_
  intro Δ i e
  exact (t.laws i).names.total (pad e (by decide))

theorem refineAt (t : Laws Γ w M F H) (h : Pf Γ (lower w l p) 24)
    (a : Pf Γ (entry F l l') 0) (b : Pf Γ (entry F q p) 0) :
    Pf Γ (lower w l' q) (U+30) := by
  have c := Laws.here t
  have vl := pad (e:=512) (firstValid h) (by decide)
  have k := c.valid (pad a (by decide)) vl
  have e : Pf Γ (Force.edge w l p) 512 :=
    pad (h.right (of_decide_eq_true rfl)) (by decide)
  have z := c.conditions.back (pad b (by decide))
  refine short (e:=U+27) z (of_decide_eq_true rfl) (of_decide_eq_true rfl) ?_
  intro Δ i q'
  refine short (e:=U+24) (carryValid i k)
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) ?_
  intro Ξ j l''
  have ij := comp i j
  have f := (t ij).edge (pad (carry ij a) (by decide)) (pad (carry j q') (by decide))
    (carryValid ij vl) (pad l'' (by decide)) (Force.carryEdge ij e)
  exact l''.andI f (of_decide_eq_true rfl)

end Lift
end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Symmetry.Image
end
