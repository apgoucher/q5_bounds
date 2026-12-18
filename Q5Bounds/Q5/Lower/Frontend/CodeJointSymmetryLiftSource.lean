import Q5Bounds.Q5.Lower.Frontend.CodeJointSymmetryLiftReply

/-! # Opening a source response and returning a target response -/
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

theorem source (t : Data Γ w B M F H g G)
    (cy : Pf Γ (entry H y b) 0) (fr : Pf Γ (entry F r' r) 0)
    (cu : Pf Γ (entry H u' u) 0) (h : Pf Γ (reply w g r u y) 609) :
    Pf Γ (reply w G r' u' b) (U+279) := by
  let P := andF (lower (w.map Fin.succ) 0 r.succ)
    (ex (andF (Atoms.EqLogic.active ((w.map Fin.succ).map Fin.succ) 1 0 y.succ.succ)
      (tripleF g.succ.succ 1 u.succ.succ 0)))
  let Q := andF (Atoms.EqLogic.active ((w.map Fin.succ).map Fin.succ) 1 0 y.succ.succ)
    (tripleF g.succ.succ 1 u.succ.succ 0)
  have i := Order.added P Γ
  have j := Order.added Q (P :: Γ.map (rename Fin.succ))
  have k := comp i j
  have z := Hit.mk h ((replySize ..).trans (by decide))
  have low := z.opened.left.pf
  have v := z.opened.right
  have a := answer (s:=1) (v:=0) (y:=y.succ.succ) (b:=b.succ.succ)
    (u:=u.succ.succ) (u':=u'.succ.succ) (r:=r.succ.succ) (r':=r'.succ.succ)
    (t.map k) (carry k cy) (carry k fr) (carry k cu)
    (carry j low) v.opened.left.pf v.opened.right.pf
  refine z.elim (p:=reply w G r' u' b) (e:=U+231) ?_ ((replySize ..).trans (by decide))
  rw [renReply]
  refine v.elim (p:=reply (w.map Fin.succ) G.succ r'.succ u'.succ b.succ) (e:=U+183) ?_
  rw [renReply]
  exact done a

attribute [local irreducible] Atoms.EqLogic.active

theorem matched (t : Data Γ w B M F H g G)
    (cp : Pf Γ (entry F p q) 0) (cx : Pf Γ (entry H x a) 0)
    (cy : Pf Γ (entry H y b) 0) (h : Pf Γ (side w g p x y) 600)
    (left : Pf Γ (lower w l' q) 0) (act : Pf Γ (Atoms.EqLogic.active w l' u' a) 0)
    (right : Pf Γ (lower w r' l') 0)
    (fl : Pf Γ (entry F l' l) 0) (cu : Pf Γ (entry H u' u) 0)
    (fr : Pf Γ (entry F r' r) 0) :
    Pf Γ (reply w G r' u' b) (U+291) := by
  have d := refineAt t.laws (pad left (by decide)) fl cp
  have inv := (Laws.here t.laws).conditions.back (pad fl (by decide))
  have e := short (e:=U+30) (Q:=lower w r l) inv (of_decide_eq_true rfl)
    (of_decide_eq_true rfl) (fun i f => refineAt (l:=r') (l':=r) (p:=l') (q:=l) (Laws.map t.laws i)
      (pad (carry i right) (by decide)) (carry i fr) f)
  have rev := (Laws.here t.laws).names.back (pad cx (by decide))
  refine short (e:=U+288) d (of_decide_eq_true rfl) (replySize ..) ?_
  intro Δ i left'
  refine short (e:=U+285) (carry i rev) (of_decide_eq_true rfl) (replySize ..) ?_
  intro Θ j ca
  have k := comp i j
  have m := (t.laws k).active (pad (carry k fl) (by decide)) (pad (carry k cu) (by decide))
    (pad ca (by decide)) (pad (carryValid k (firstValid left)) (by decide))
    (pad (carryValid j (firstValid left')) (by decide)) (pad (carryActive k act) (by decide))
  refine short (e:=U+282) m ((Atoms.EqLogic.activeDepth ..).trans (by decide)) (replySize ..) ?_
  intro Ξ z c
  have kz := comp k z
  refine short (e:=U+279) (carry kz e) (of_decide_eq_true rfl) (replySize ..) ?_
  intro Λ o last
  have f := comp kz o
  have old := ask (l:=l) (r:=r) (u:=u) (w:=w) (p:=p) (x:=x) (y:=y) (g:=g)
    (carry f h) (pad (carry (comp (comp j z) o) left') (by decide))
    (pad (carryActive o c) (by decide)) (pad last (by decide))
  exact source (y:=y) (u:=u) (r:=r) (t.map f) (carry f cy) (carry f fr) (carry f cu) old

end Lift
end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Symmetry.Image
end
