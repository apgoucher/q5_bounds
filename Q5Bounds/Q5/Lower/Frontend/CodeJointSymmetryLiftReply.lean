import Q5Bounds.Q5.Lower.Frontend.CodeJointSymmetryLiftTriple
import Q5Bounds.Q5.Lower.Frontend.CodeJointSymmetryLiftBinders

/-! # Mapping the two existential witnesses

After the source response has been opened, map its condition by F
and its active child by H. Keep the very same target child in the
activity proof and the image triple. -/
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

private theorem answerAt (t : Data Γ w B M F H g G)
    (cy : Pf Γ (entry H y b) 0) (fr : Pf Γ (entry F r' r) 0)
    (cu : Pf Γ (entry H u' u) 0) (low : Pf Γ (lower w s r) 24)
    (act : Pf Γ (Atoms.EqLogic.active w s v y) 24) (h : Pf Γ (tripleF g s u v) 24)
    (fs : Pf Γ (entry F s s') 0) (hv : Pf Γ (entry H v v') 0) :
    Pf Γ (reply w G r' u' b) (U+87) := by
  have l := refineAt t.laws low fs fr
  have q := triple t h fs cu hv
  refine short (e:=U+84) l (of_decide_eq_true rfl) (replySize ..) ?_
  intro Δ i e
  have k := (t.laws i).active (pad (carry i fs) (by decide)) (pad (carry i hv) (by decide))
    (pad (carry i cy) (by decide)) (pad (carryValid i (firstValid low)) (by decide))
    (pad (firstValid e) (by decide)) (pad (carryActive i act) (by decide))
  exact join (s:=s') (v:=v') e (pad k (by decide)) (carry i q)

theorem answer (t : Data Γ w B M F H g G)
    (cy : Pf Γ (entry H y b) 0) (fr : Pf Γ (entry F r' r) 0)
    (cu : Pf Γ (entry H u' u) 0) (low : Pf Γ (lower w s r) 24)
    (act : Pf Γ (Atoms.EqLogic.active w s v y) 24) (h : Pf Γ (tripleF g s u v) 24) :
    Pf Γ (reply w G r' u' b) (U+183) := by
  have z := cond t.laws (pad (firstValid low) (by decide))
  have ly := ((Laws.here t.laws).names.ends (pad cy (by decide))).1
  have n := child t ly (pad act (by decide))
  refine openOne (q:=reply w G r' u' b) (e:=U+135) z
    (of_decide_eq_true rfl) ((replySize ..).trans (by decide)) ?_
  intro Δ i fs
  rw [renReply]
  have hv : Pf Δ (ex (entry H.succ.succ v.succ.succ 0)) (U+6) := carry i n
  refine openOne (q:=reply (w.map Fin.succ) G.succ r'.succ u'.succ b.succ) (e:=U+87) hv
    (of_decide_eq_true rfl) ((replySize ..).trans (by decide)) ?_
  intro Θ j av
  rw [renReply]
  have k := comp i j
  have ak := carryActive k act
  exact answerAt (s':=1) (v':=0) (s:=s.succ.succ) (v:=v.succ.succ)
    (y:=y.succ.succ) (u:=u.succ.succ) (r:=r.succ.succ) (t.map k) (carry k cy) (carry k fr) (carry k cu)
    (carry k low) ak (carry k h) (carry j fs) av

end Lift
end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Symmetry.Image
end
