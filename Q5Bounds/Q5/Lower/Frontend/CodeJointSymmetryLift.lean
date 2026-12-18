import Q5Bounds.Q5.Lower.Frontend.CodeJointSymmetryLiftSource

/-! # Transport of one arbitrary side of a certificate

Choose preimages of the two refinements and of the active child using
totality on the level. The parent entry gives the bound required for
that child. In particular the proof does not assume the old triple
has live operands or a valid upper endpoint. -/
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

theorem challenges (t : Data Γ w B M F H g G)
    (cp : Pf Γ (entry F p q) 0) (cx : Pf Γ (entry H x a) 0)
    (cy : Pf Γ (entry H y b) 0) (h : Pf Γ (side w g p x y) 600)
    (left : Pf Γ (lower w l' q) 0) (act : Pf Γ (Atoms.EqLogic.active w l' u' a) 0)
    (right : Pf Γ (lower w r' l') 0) :
    Pf Γ (reply w G r' u' b) (U+435) := by
  have l := cond t.laws (pad (firstValid left) (by decide))
  have low := ((Laws.here t.laws).names.ends (pad cx (by decide))).2
  have u := child t low (pad act (by decide))
  have r := cond t.laws (pad (firstValid right) (by decide))
  refine openOne (q:=reply w G r' u' b) (e:=U+387) l
    (of_decide_eq_true rfl) ((replySize ..).trans (by decide)) ?_
  intro Δ i fl
  rw [renReply]
  have exU : Pf Δ (ex (entry H.succ.succ u'.succ.succ 0)) (U+6) := carry i u
  refine openOne (q:=reply (w.map Fin.succ) G.succ r'.succ u'.succ b.succ)
    (e:=U+339) exU (of_decide_eq_true rfl) ((replySize ..).trans (by decide)) ?_
  intro Θ j cu
  rw [renReply]
  have k := comp i j
  have exR : Pf Θ (ex (entry F.succ.succ.succ r'.succ.succ.succ 0)) (U+3) := carry k r
  refine openOne (q:=reply (w.map (Fin.succ ∘ Fin.succ)) G.succ.succ r'.succ.succ
    u'.succ.succ b.succ.succ) (e:=U+291) exR (of_decide_eq_true rfl)
    ((replySize ..).trans (by decide)) ?_
  intro Ξ z fr
  rw [renReply]
  have f := comp k z
  let up := Fin.succ ∘ Fin.succ ∘ (Fin.succ : Fin n → Fin (n+1))
  have ak := carryActive f act
  exact matched (p:=up p) (q:=up q) (x:=up x) (a:=up a) (y:=up y) (b:=up b)
    (l':=up l') (u':=up u') (r':=up r') (l:=2) (u:=1) (r:=0)
    (t.map f) (carry f cp) (carry f cx) (carry f cy) (carry f h)
    (carry f left) ak (carry f right) (carry (comp j z) fl) (carry z cu) fr

theorem sideAt (t : Data Γ w B M F H g G)
    (cp : Pf Γ (entry F p q) 0) (cx : Pf Γ (entry H x a) 0)
    (cy : Pf Γ (entry H y b) 0) (h : Pf Γ (side w g p x y) 600) :
    Pf Γ (side w G q a b) (U+453) := by
  apply introduce (d:=U+435)
  intro m Δ f i l u r d c e
  exact challenges (p:=f p) (x:=f x) (y:=f y) (q:=f q) (a:=f a)
    (t.map i) (carry i cp) (carry i cx) (carry i cy) (carry i h) d c e

end Lift

open Lift (short U)

theorem sideOfLaws (s : Setup Γ w B M) (h : Laws Γ w M F H) : Side Γ w M F H := by
  intro m Δ f i g G p x y q a b img cp cx cy old
  have t : Lift.Data Δ (w.map f) (f B) (f M) (f F) (f H) g G :=
    ⟨s.map i,Laws.map h i,img⟩
  have sm : depth (side (w.map f) G q a b) ≤ 100 :=
    (Atoms.Equation.sideDepth ..).trans (by decide)
  refine pad (short (e:=U+459) cp (of_decide_eq_true rfl) sm ?_) (by decide)
  intro Θ j fp
  refine short (e:=U+456) (carry j cx) (of_decide_eq_true rfl) sm ?_
  intro Ξ l hx
  have k := comp j l
  refine short (e:=U+453) (carry k cy) (of_decide_eq_true rfl) sm ?_
  intro Λ z hy
  have u := comp k z
  exact Lift.sideAt (p:=p) (x:=x) (y:=y) (t.map u)
    (carry (comp l z) fp) (carry z hx) hy (carry u old)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Symmetry.Image
end
