import Q5Bounds.Q5.Lower.Frontend.CodeSiteRankPairRows
import Q5Bounds.Q5.Lower.Frontend.CodeDecideBackward

/-! # Reading the forced disjunction into the literal pair

At any refinement denying membership, every further refinement
forcing the first equality would activate the first row. This gives
the forced negation needed to use the disjunction. The second
equality now activates the second row at the denying condition.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open Atoms.EqLogic (memAt eqAt carryEq)
open Force
open Decide
variable {n : Nat} {Γ : List (HF.Formula n)} {w : Site n} {t x y a b z u : Fin n}

namespace PairRows

private theorem noLeft (A : Foundation.Data Γ w) (eqs : Order.EqEnv Γ)
    (rows : PairRows Γ a b z) (vt : Pf Γ (Force.valid w t) 512)
    (xa : Pf Γ (eqAt w t x a) (2^245 + 4)) (no : Pf Γ (notMem w t u z) 512) :
    Pf Γ (notEq w t u x) (Decide.H+1000) := by
  apply pad (belowI (σ:=two u x) (a:=.eq 0 1) (b:=.bot) (d:=Decide.H+950)
    (by decide) ?_) (by decide)
  intro m Δ f i p vp pt ux
  rw [SetArithmetic.two_map] at ux
  have B := A.map i
  have left := ((rows.map i).both (eqs.map i) (w.map f) p).1
  have pa := B.lowerEq (carryValid i vt) vp pt (carryEq i xa)
  have ua := ap (ap (ap (B.here.trans p (f u) (f x) (f a)) vp) ux) pa
  have uz := assignChild B vp (pad left (by decide)) ua
  exact pad (denyMem vp pt (carryNotMem i no) uz) (by decide)

theorem backward (A : Foundation.Data Γ w) (eqs : Order.EqEnv Γ)
    (rows : PairRows Γ a b z) (vt : Pf Γ (Force.valid w t) 512)
    (xa : Pf Γ (eqAt w t x a) (2^245)) (yb : Pf Γ (eqAt w t y b) (2^245))
    (h : Pf Γ (tr w t (three u x y) (orF (.eq 0 1) (.eq 0 2))) 512) :
    Pf Γ (memAt w t u z) (2^247) := by
  apply pad (regular (σ:=two u z) (d:=Decide.H+2100) A vt (.mem 0 1) (by decide) ?_) (by decide)
  intro m Δ f i q vq qt no
  rw [SetArithmetic.two_map] at no
  have n : Pf Δ (notMem (w.map f) q (f u) (f z)) 512 := no
  have B := A.map i
  have ca := B.lowerEq (carryValid i vt) vq qt (carryEq i xa)
  have cb := B.lowerEq (carryValid i vt) vq qt (carryEq i yb)
  have a' := noLeft B (eqs.map i) (rows.map i) vq (pad ca (by decide)) n
  have g := carryTr i h
  rw [SetArithmetic.three_map] at g
  have uy := Force.mp (σ:=three (f u) (f x) (f y)) (a:=N (.eq 0 1)) (b:=.eq 0 2)
    (e:=Decide.H+1000) (by decide) g (pad vq (by decide)) (pad qt (by decide)) a'
  have ub := ap (ap (ap (B.here.trans q (f u) (f y) (f b)) vq) uy) cb
  have right := ((rows.map i).both (eqs.map i) (w.map f) q).2
  have uz := assignChild B vq (pad right (by decide)) ub
  exact pad (denyMem vq (self B.order (pad vq (by decide))) n uz) (by decide)

end PairRows
end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing
end
