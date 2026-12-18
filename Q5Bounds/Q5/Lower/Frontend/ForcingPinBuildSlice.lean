import Q5Bounds.Q5.Lower.Frontend.ForcingPinBuildRaw

/-! # Restriction of an earlier test at an arbitrary regular stage -/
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

open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open GraphKit.Orders (dep_in)
variable {c g x r : Fin n}

/- For c ∈ t, a cut of a = x|t at c is a cut of x at c. Membership
in the level at c implies membership in the level at t. The other
direction is just inclusion. This carries the same history test across
the two cuts without using any negative limit-stage hypothesis. -/
structure RegularSlice (Γ : List (HF.Formula n)) (x t a c : Fin n) : Prop extends Ground Γ where
  reg : Pf Γ (regularF t) 512
  lev : Hit Γ (ex (level t.succ 0)) 296
  cut : Hit Γ (cutF x t a) 24
  mem : Pf Γ (.mem c t) 0

theorem RegularSlice.map (h : RegularSlice Γ x t a c) (i : Force.extend f Γ Δ) :
    RegularSlice Δ (f x) (f t) (f a) (f c) := by
  have k := carry i h.reg
  rw [renReg] at k
  exact ⟨h.toGround.map i,k,h.lev.shiftExists i,h.cut.shiftCut i,carry i h.mem⟩

theorem RegularSlice.liftCut (h : RegularSlice Γ x t a c) (i : Hit Γ (cutF a c b) 24) :
    Pf Γ (cutF x c b) (2^100+1200) := by
  let p := HF.Formula.mem 0 b.succ
  let q := Order.Compose.belongs 0 x.succ c.succ
  have j := i.fresh.left.start
  have r := (h.cut.shiftCut (added p Γ)).was j.left.pf
  have u := (done r.left.pf).leftRight (done j.right.pf)
  have z : Hit (q :: Γ.map (rename Fin.succ)) q 0 := by
    have e := dep_in 0 c.succ
    exact ⟨get List.mem_cons_self,by simp only [q,Order.Compose.belongs,depth_and,depth]; omega⟩
  have s := h.map (added q Γ)
  have w := Order.Compose.mono s.toGround (ordinal s.reg) s.lev s.mem z.right.pf
  have l := s.cut.put (pad z.left.pf (by decide : 24 ≤ 2^100+1024)) w
  have k := i.shiftCut (added q Γ)
  have d := k.put l (pad z.right.pf (by decide : 24 ≤ 2^100+1049))
  exact pad ((u.imp.leftRight (done d).imp).all (Order.Compose.small (dep_cut x c b))) (by decide)

theorem RegularSlice.trigger (h : RegularSlice Γ x t a c) (i : Pf Γ (test g a c r) 0) :
    Pf Γ (test g x c r) (2^100+1284) := by
  let P := andF (cutF a.succ c.succ 0) (tripleF g.succ c.succ r.succ 0)
  have z := Hit.mk i (Order.Compose.small (depthTest ..))
  have w := (h.map (added P Γ)).liftCut z.opened.left
  refine z.elim (e:=2^100+1236) ?_ (Order.Compose.small (depthTest g x c r))
  rw [renTest]
  apply Goal.witness (P:=andF (cutF x.succ.succ c.succ.succ 0)
    (tripleF g.succ.succ c.succ.succ r.succ.succ 0)) 0
  rw [Line.rename_and,renCut,renTriple]
  exact (done w).leftRight (done z.opened.right.pf)

open Term (consistentF)
open GraphKit.Orders (dep_con)
open private Order.Compose.one from Q5Bounds.Q5.Lower.Frontend.CodeComposeFire

private theorem identity (p : HF.Formula n) : Goal Γ (p.imp p) 2 :=
  (done (get (d:=0) (Γ:=p :: Γ) List.mem_cons_self)).imp

/-- For the diagonal comparison, uniqueness transfers by inclusion
alone. The second conjunct is the identity implication. -/
theorem onDiagonal (cut : Hit Γ (cutF x t a) 24)
    (v : Pf Γ (consistentF g x x c r) (2^100+1472)) :
    Pf Γ (consistentF g a a c r) (2^100+1550) := by
  have f := Force.comp (Order.Compose.up Γ) (Order.Compose.up _)
  have j := (Hit.mk v (Order.Compose.small (dep_con ..))).fresh.fresh
  have z := Order.Compose.one (cut.shiftCut f) (g:=g.succ.succ) (c:=c.succ.succ)
    (r:=r.succ.succ) (i:=1) (y:=0) j.left
  exact pad ((z.leftRight (identity _)).all.all
    (Order.Compose.small (dep_con g a a c r))) (by decide)

end PinBuild

end Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite
end
