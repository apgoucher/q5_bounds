import Q5Bounds.Q5.Lower.Frontend.ForcingPinBuildSource
import Q5Bounds.Q5.Lower.Frontend.ForcingPinBuildSlice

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

private theorem evaluate (k : Pf Γ (stepF g s x x) 0)
    (i : Pf Γ (.mem c s) 566) (v : Pf Γ (coordinateF c) 0)
    (b : Pf Γ (Order.Compose.test g x c r) (2^100+1284)) :
    Pf Γ (consistentF g x x c r) (2^100+1472) := by
  have a := (unpack k).right.right.right.atSlot c
  simp only [rename,renCoord,renTest,renCons] at a
  have h := ((a.ap i).ap v).atSlot r
  rw [rename,renTest,renCons] at h
  exact pad (h.ap b).pf (by decide)

theorem stepCut (k : Ground Γ) (reg : Pf Γ (regularF t) 512)
    (big : Pf Γ (regularF s) 512) (i : Pf Γ (.mem t s) 0)
    (v : Pf Γ (stepF g s x x) 0) (cut : Hit Γ (cutF x t a) 24) :
    Pf Γ (stepF g t a a) (2^100+1636) := by
  have lev := levelExists (unpack v).left.pf i
  have rawx := (unpack v).right.right.left
  have b := cutBound reg (rawx.pad (by decide)) cut
  have u := fromLower k (ordinal reg) lev b
  refine Order.Compose.build (g:=g) (s:=t) (x:=a) (y:=a) (d:=2^100+1550) (pad u (by decide)) (pad u (by decide))
    (pad (rawCut cut rawx) (by decide)) ?_
  intro m Δ σ j c r mem cc test
  have reg' := carry j reg
  rw [renReg] at reg'
  have h : RegularSlice Δ (σ x) (σ t) (σ a) c :=
    ⟨k.map j,reg',lev.shiftExists j,cut.shiftCut j,mem⟩
  have ord := carry j (ordinal big)
  rw [renOrd] at ord
  have old := Order.Compose.trans ord (t:=σ t) (carry j i) mem
  exact onDiagonal (cut.shiftCut j)
    (evaluate (stepCarry j v) old cc (h.trigger test))

theorem historyCut (big : Pf Γ (regularF s) 512) (i : Pf Γ (.mem t s) 0)
    (h : Pf Γ (Order.history g s) 24) : Pf Γ (Order.history g t) 573 := by
  have z : Hit Γ (.all (.imp (.mem 0 s.succ) (Order.Compose.rows g.succ 0))) 24 :=
    ⟨h,Order.Compose.small (histDepth g s)⟩
  let p := HF.Formula.mem 0 t.succ
  have j := added p Γ
  have a := carry j (ordinal big)
  rw [renOrd] at a
  have b := Order.Compose.trans a (x:=0) (t:=t.succ) (carry j i)
    (get (Γ:=p :: Γ.map (rename Fin.succ)) (u:=p) (d:=0) List.mem_cons_self)
  have r := (z.fresh.under p).ap b
  exact (done r.pf).imp.all (Order.Compose.small (histDepth g t))

end PinBuild

end Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite
end
