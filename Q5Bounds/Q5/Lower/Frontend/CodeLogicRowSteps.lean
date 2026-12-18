import Q5Bounds.Q5.Lower.Frontend.CodeLogicRowBody

/-! # The five quantified logical schemata in set deduction -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open Q5Bounds.Choice.SetForcing
open CodeInduction
open Source.Forcing Source.Forcing.Arithmetic.Test
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename)
open private Line.rename_and Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

variable {n m d : Nat} {Γ : List (HF.Formula n)} {s : Fin 6 → Fin n}
namespace Row.Quantified
open Children (D cap answer lift)
open GraphKit (depth_ex)
variable {j e h : Nat} {p q r : HF.Formula n}

variable (s : Fin 6 → Fin n) (σ : Fin n)
  {a l b c : HF.Formula n} {x y f : HF.Formula (n+2)}

private theorem small (h : depth p ≤ 800) : depth p ≤ 805 := h.trans (by decide)

private theorem outImp (b : depth p ≤ 822) (c : depth q ≤ 822) :
    depth (p.imp q) ≤ 900 := by rw [depth]; omega

private theorem midImp (b : depth p ≤ 800) (c : depth q ≤ 800) :
    depth (p.imp q) ≤ 805 := by rw [depth]; omega

/-- 20. Use the extension supplied by the substitution test. -/
theorem specialize (ha : depth a ≤ 800) (hl : depth l ≤ 800) (hp : depth p ≤ 800)
    (hx : depth x ≤ 800) :
    Closes a (single a l p (l.imp (allE s σ x)) (someE s σ (x.imp (old p)))) := by
  have run := (useImp x (old p) (small hx) (small (oldDepth hp))).exit s σ (p:=p)
  refine closeSingle ha hl hp (outImp (hl.trans (by decide)) run.first)
    (run.second.trans (by decide)) ?_
  intro Γ u v h
  exact (run.applyAt (ap u h) v).enlarge le_rfl (by decide)

/-- 21. The implication and the antecedent use the same new assignment. -/
theorem distribute (ha : depth a ≤ 800) (hl : depth l ≤ 800) (hr : depth r ≤ 800)
    (hb : depth b ≤ 800) (hc : depth c ≤ 800)
    (hf : depth f ≤ 800) (hx : depth x ≤ 800) (hy : depth y ≤ 800) :
    Closes a (double a l r b c (l.imp (allE s σ f)) (b.imp (allE s σ x))
      ((allE s σ y).imp c) (allE s σ (f.imp (x.imp y)))) := by
  have i := (applyImp f (x.imp y) (small hf) (midImp hx hy)).all s σ
  have j := (applyImp x y (small hx) (small hy)).all s σ
  refine closeDouble ha hl hr hb hc
    (outImp (hl.trans (by decide)) (i.second.trans (by decide)))
    (outImp (hb.trans (by decide)) (j.second.trans (by decide)))
    (outImp (j.out.trans (by decide)) (hc.trans (by decide)))
    (i.first.trans (by decide)) ?_
  intro Γ u v g k h w
  have xy := i.applyAt k (ap u h)
  exact (ap g (j.applyAt xy (ap v w))).enlarge le_rfl (by decide)

/-- 22. Weaken the antecedent through both binders. -/
theorem vacuous (ha : depth a ≤ 800) (hp : depth p ≤ 800) (hr : depth r ≤ 800)
    (hy : depth y ≤ 800) :
    Closes a (single a p r ((allE s σ y).imp r) (allE s σ ((old p).imp y))) := by
  have i := (applyImp (old p) y (small (oldDepth hp)) (small hy)).all s σ
  refine closeSingle ha hp hr
    (outImp (i.out.trans (by decide)) (hr.trans (by decide))) (i.first.trans (by decide)) ?_
  intro Γ u v h
  exact (ap u (i.applyAt v (raiseTwice s σ h hp))).enlarge le_rfl (by decide)

/-- 23. Retain the witnesses of the instantiation test. -/
theorem introduce (ha : depth a ≤ 800) (hp : depth p ≤ 800) (hr : depth r ≤ 800)
    (hy : depth y ≤ 800) :
    Closes a (single a p r ((someE s σ y).imp r) (someE s σ ((old p).imp y))) := by
  have i := (useImp (old p) y (small (oldDepth hp)) (small hy)).some s σ
  refine closeSingle ha hp hr
    (outImp i.out (hr.trans (by decide))) (i.second.trans (by decide)) ?_
  intro Γ u v h
  exact (ap u (i.applyAt (raiseTwice s σ h hp) v)).enlarge le_rfl (by decide)

/-- 24. The last transfer has an old conclusion and closes both witnesses. -/
theorem eliminate (ha : depth a ≤ 800) (hl : depth l ≤ 800) (hr : depth r ≤ 800)
    (hb : depth b ≤ 800) (hc : depth c ≤ 800)
    (hf : depth f ≤ 800) (hx : depth x ≤ 800) (hy : depth y ≤ 800) :
    Closes a (double a l r b c (l.imp (allE s σ f)) (b.imp (someE s σ x))
      (allE s σ (f.imp (x.imp y))) (allE s σ (y.imp (old c)))) := by
  have i := (applyImp f (x.imp y) (small hf) (midImp hx hy)).all s σ
  have j := (applyImp x y (small hx) (small hy)).some s σ
  have k := (applyImp y (old c) (small hy) (small (oldDepth hc))).exit s σ (p:=c)
  refine closeDouble ha hl hr hb hc
    (outImp (hl.trans (by decide)) (i.second.trans (by decide)))
    (outImp (hb.trans (by decide)) j.second)
    (i.first.trans (by decide)) (k.first.trans (by decide)) ?_
  intro Γ u v g t h w
  have xy := i.applyAt g (ap u h)
  have z := j.applyAt xy (ap v w)
  exact (k.applyAt t z).enlarge le_rfl (by decide)

end Row.Quantified
end Q5Bounds.Frontend.SetProof
end
