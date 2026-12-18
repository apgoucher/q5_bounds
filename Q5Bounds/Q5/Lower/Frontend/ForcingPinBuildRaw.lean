import Q5Bounds.Q5.Lower.Frontend.ForcingPinApply

/-! # Restricting a raw support at the retained initial level -/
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

/- A row of the cut belongs to p and to V_t. The rank clause for p
at the regular stage t therefore bounds every row of the cut in the
same V_b with b ∈ t. Apply the hierarchy equation to this bound.
Regularity suffices even when t itself is not a forcing coordinate. -/

theorem readCarrier (v : Pf Γ (Pin.carrier B s) 48) (p : Fin n) :
    Pf Γ ((HF.Formula.mem p B).imp (relationF s p p)) 154 ∧
    Pf Γ ((relationF s p p).imp (.mem p B)) 154 := by
  have a := Order.spec (P:=carrierF) (C:=B) (s:=s) (pad v (by decide)) p
    ((dep_relation 1 0 0).trans (by decide))
  rw [renameCarrier] at a
  exact a

theorem rawOfMember (v : Pf Γ (Pin.carrier B s) 48) (vp : Pf Γ (.mem p B) 0) :
    Hit Γ (raw p) 203 := by
  have a := ap (readCarrier v p).1 vp
  have j : Hit Γ (ex (Order.record 0 s.succ p.succ p.succ)) 155 :=
    ⟨a,Order.Compose.small (dep_relation s p p)⟩
  have k := (unpack j.opened.right.pf).right.right.left
  have small := Order.Compose.small (depthRaw p)
  refine ⟨j.elim (p:=raw p) (e:=96) ?_ small,small⟩
  rw [renRaw]
  exact done k.pf

private theorem bound (h : Hit Γ (cutF p t a) 24) (i : Hit Γ (Order.Compose.rank p t b) 24) :
    Pf Γ (bounded a b) 83 := by
  let q := HF.Formula.mem 0 a.succ
  have u := (h.shiftCut (added q Γ)).was (w:=0) (get (u:=q) (d:=0) List.mem_cons_self)
  have j := ((i.fresh.under q).ap u.left.pf).ap u.right.pf
  exact (done j.pf).imp.all (Order.Compose.small (boundedDepth ..))

theorem cutBound (reg : Pf Γ (regularF t) 512)
    (v : Hit Γ (raw p) 203) (h : Hit Γ (cutF p t a) 24) :
    Pf Γ (lowerBound a t) 561 := by
  let P := andF (.mem 0 t.succ) (Order.Compose.rank p.succ t.succ 0)
  have l := v.ranksAt reg
  have z := bound (h.shiftCut (added P Γ)) l.opened.right
  have m := lowerOfBound l.opened.left.pf z
  refine l.elim (e:=119) ?_ (Order.Compose.small (lowerDepth a t))
  rw [renLower]
  exact done m

open Q5Bounds.Theory (ordinalFormula)
theorem ordinal (k : Pf Γ (regularF t) 512) : Pf Γ (ordinalFormula t) 536 := by
  have h := Hit.mk k (Order.Compose.small (regDepth ..))
  rw [regularF,GraphKit.Orders.regular,Line.rename_and] at h
  exact h.left.pf

theorem inFirst (k : Ground Γ) (reg : Pf Γ (regularF t) 512)
    (lev : Pf Γ (level t L) 512) (v : Pf Γ (Pin.carrier B s) 48)
    (vp : Pf Γ (.mem p B) 0) (h : Pf Γ (cutF p t a) 0) :
    Pf Γ (.mem a L) (2^100+64) := by
  have r := cutBound reg (rawOfMember v vp)
    ⟨pad h (by decide),Order.Compose.small (dep_cut ..)⟩
  have j := ((k.uniformAt (ordinal reg)).values lev).character a
  exact pad (j.right.ap r).pf (by decide)

end PinBuild

end Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite
end
