import Q5Bounds.Q5.Lower.Frontend.ForcingPinBuildStep

/-! # Preservation of the recursive carrier test by a regular cut -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open Source.Forcing Source.Forcing.Realize
open Q5Bounds.Choice.SetForcing
open SetArithmetic (rename two three)
open GraphKit
open Force
open private Line.rename_comp Line.rename_and
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

open Q5Bounds.Frontend.SetProof.Order
open Order.Compose
open GraphKit.Orders (cutF dep_cut regularF dep_relation carrierF relationF stepF)
open private Order.spec from Q5Bounds.Q5.Lower.Frontend.CodeSetOrderRead
open private Given Given.mk Given.left Given.right Given.pf Given.split
  from Q5Bounds.Q5.Lower.Frontend.CodeOrderRegular
open private anchorDepth from Q5Bounds.Q5.Lower.Frontend.ForcingBearing
open private Pin.reg from Q5Bounds.Q5.Lower.Frontend.ForcingBearingStep

namespace PinBuild
variable {n m : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {t p a b u B L s : Fin n}

open GraphKit.Orders (coordinateF dep_step)
open Term (consistentF)
variable {g x c r : Fin n}

theorem recordCut (k : Ground Γ) (reg : Pf Γ (regularF t) 512)
    (big : Pf Γ (regularF s) 512) (i : Pf Γ (.mem t s) 0)
    (v : Hit Γ (Order.record g s x x) 0) (cut : Hit Γ (cutF x t a) 24) :
    Goal Γ (relationF t a a) (2^100+1696) := by
  let p := stepF g s x x
  have j := stepCut (g:=g) (x:=x) (k.push p) (extra p reg) (extra p big) (extra p i)
    (get (u:=p) List.mem_cons_self) (cut.under p)
  have w := j.inlineProof v.right.pf
  have h := historyCut big i v.left.pf
  apply Goal.witness (d:=2^100+1684) (P:=Order.record 0 t.succ a.succ a.succ) g
  rw [renameRecord]
  exact (done h).leftRight (done w)

theorem diagonalCut (k : Ground Γ) (reg : Pf Γ (regularF t) 512)
    (big : Pf Γ (regularF s) 512) (i : Pf Γ (.mem t s) 0)
    (v : Pf Γ (relationF s x x) 155) (cut : Pf Γ (cutF x t a) 0) :
    Pf Γ (relationF t a a) (2^100+1744) := by
  let P := Order.record 0 s.succ x.succ x.succ
  have z : Hit Γ (ex P) 155 := ⟨v,Order.Compose.small (dep_relation s x x)⟩
  have reg' := carry (added P Γ) reg
  have big' := carry (added P Γ) big
  rw [renReg] at reg' big'
  have c : Hit Γ (cutF x t a) 24 :=
    ⟨pad cut (by decide),Order.Compose.small (dep_cut ..)⟩
  refine z.elim (p:=relationF t a a) (e:=2^100+1696) ?_ (Order.Compose.small (dep_relation t a a))
  rw [renameRelation]
  exact recordCut (k.next P) reg' big' (carry (added P Γ) i) z.opened (c.shiftCut (added P Γ))

end PinBuild

end Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite
end
