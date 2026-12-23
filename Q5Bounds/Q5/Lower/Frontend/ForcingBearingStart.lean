import Q5Bounds.Q5.Lower.Frontend.ForcingBearingPin

/-! # Fixed points of the graph at the first level -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Bearing.Pin
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open Source.Forcing Source.Forcing.Realize
open Q5Bounds.Choice.SetForcing
open SetArithmetic (rename)
open GraphKit (depth depth_rename)
open Force (Pf ap pad)
open Order.Compose (Hit)

variable {n d : Nat} {Γ : List (HF.Formula n)} {A e p y : Fin n}

open Q5Bounds.Frontend.SetProof.Order
open private Given Given.mk Given.pf Given.left Given.right Given.split
  from Q5Bounds.Q5.Lower.Frontend.CodeOrderRegular
open private anchorDepth from Q5Bounds.Q5.Lower.Frontend.ForcingBearing

variable {a : Fin 8 → Fin n}

/-- The level set at slot 7 is fixed by the common functional graph. -/
theorem fixed (h : Pf Γ (rename a anchor) d) :
    Pf Γ (.all (.imp (.mem 0 (a 7).succ) (entry (a 0).succ 0 0))) (d+168) ∧
    Pf Γ (functional (a 0)) (d+168) := by
  have b := Given.mk h
    ((depth_rename a anchor).le.trans (anchorDepth.trans (by decide)))
  have g := Given.left (Given.split b)
  have t := Given.right (Given.split g)
  have u := Given.right (Given.split t)
  have v := Given.right (Given.split u)
  have z := Given.right (Given.split (Given.left (Given.split v)))
  have w := Given.right (Given.split (Given.right (Given.split v)))
  exact ⟨pad (Given.pf z) (by omega), Given.pf (Given.left (Given.split w))⟩

private theorem acts (v : Pf Γ (.all (.imp (.mem 0 A.succ) (entry e.succ 0 0))) d)
    (h : Pf Γ (functional e) d) (hp : Pf Γ (.mem p A) 0) (u : Pf Γ (entry e p y) 0) :
    Pf Γ (.eq p y) (d+8) := by
  have f := Hit.mk h (show depth (functional e) ≤ 430 from of_decide_eq_true rfl)
  have a := Hit.mk v (show depth (.all (.imp (.mem 0 A.succ) (entry e.succ 0 0))) ≤ 430
    from of_decide_eq_true rfl)
  have b : Hit Γ ((HF.Formula.mem p A).imp (entry e p p)) (d+2) := a.atSlot p
  have c : Hit Γ ((entry e p p).imp ((entry e p y).imp (.eq p y))) (d+6) :=
    ((f.atSlot p).atSlot p).atSlot y
  exact pad ((c.ap (b.ap hp).pf).ap u).pf (by omega)

end Q5Bounds.Frontend.SetProof.Prepared.Bearing.Pin
end
