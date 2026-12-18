import Q5Bounds.Q5.Lower.Frontend.CodeInitialRegularInputs
import Q5Bounds.Q5.Lower.Frontend.ForcingSignedMoves

/-! # Moving a statement at three graph entries in either direction -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Initial
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open GraphKit
open Force (Pf K get ap pad extend carry)
open Measure.Pinned (registered binary image emptyTail emptyProof renBinary bothWays)
open GraphKit.Premise (atIndex)
open Q5Bounds.Theory (ordinalFormula)
open Order.Compose (Hit Goal done small)
open private Line.rename_comp Line.rename_and Line.rename_ex
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d h k : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {E x y z u v w κ l W R U i a b r t : Fin n}
  {P : HF.Formula 3} {p q : HF.Formula n}

open Measure.Pinned.Signed
open private Measure.Pinned.Signed.tri Measure.Pinned.Signed.links3
  Measure.Pinned.Signed.renTri Measure.Pinned.Signed.threeExact
  Measure.Pinned.Signed.join3 from Q5Bounds.Q5.Lower.Frontend.ForcingSignedMoves

theorem applyThree (s : depth P ≤ 470)
    (law : Pf Γ (registered E (.move P)) 0)
    (xu : Pf Γ (entry E x u) d) (yv : Pf Γ (entry E y v) d)
    (zw : Pf Γ (entry E z w) d) (pay : 12 ≤ d) :
    Pf Γ (Superhuge.both (rename (three x y z) P) (rename (three u v w) P)) (d+73) := by
  have r : depth (Clause.law (.move P)) ≤ 525 :=
    (Clause.depth_law _).trans (Nat.add_le_add_right (Nat.add_le_add_right s (5*3)) 40)
  rw [registered,Measure.Pinned.Signed.threeExact] at law
  rw [Measure.Pinned.Signed.threeExact] at r
  have c := law.specialise z (capGap (r.trans (by decide)))
  have c := c.specialise y (capGap (by simp only [depth] at r ⊢; omega))
  have c := c.specialise x (capGap (by simp only [depth] at r ⊢; omega))
  have c := c.specialise w (capGap (by simp only [depth] at r ⊢; omega))
  have c := c.specialise v (capGap (by simp only [depth] at r ⊢; omega))
  have c := c.specialise u (capGap (by simp only [depth] at r ⊢; omega))
  simp only [Superhuge.both,Line.rename_and,rename,Measure.Pinned.Signed.renTri] at c
  have p : Pf Γ ((Measure.Pinned.Signed.links3 E x y z u v w).imp
      (Superhuge.both (Measure.Pinned.Signed.tri P x y z) (Measure.Pinned.Signed.tri P u v w))) 12 := c
  exact pad (ap p (Measure.Pinned.Signed.join3 xu yv zw (by omega))) (by omega)

private theorem applyLaw (s : depth P ≤ 150)
    (law : Pf Γ (registered E (.move P)) 0)
    (xu : Pf Γ (entry E x u) (2^238)) (yv : Pf Γ (entry E y v) (2^238))
    (zw : Pf Γ (entry E z w) (2^238)) :
    Hit Γ (Superhuge.both (rename (three x y z) P) (rename (three u v w) P)) (2^238+73) := by
  refine ⟨applyThree (s.trans (by decide)) law xu yv zw (by decide),?_⟩
  simp only [Superhuge.both,depth_and,depth,depth_rename]
  omega

/-- Reversing the existential does not require a preimage of its witness. -/
theorem Regular.pullValue (s : Regular Γ E R κ l)
    (ar : Pf Γ (entry E a b) 0) (pt : Pf Γ (entry E x x) (2^238))
    (hi : Pf Γ (.mem i l) 0) (val : Pf Γ (entry b x i) 0) :
    Hit Γ (ex (andF (.mem 0 κ.succ) (entry a.succ x.succ 0))) (2^238+98) := by
  have c := applyLaw (by decide +kernel) s.value (pad ar (by decide)) pt s.edge
  have q : Pf Γ (ex (andF (.mem 0 l.succ) (entry b.succ x.succ 0))) 36 :=
    Deriv.exI i (hi.andI val (of_decide_eq_true rfl)) (of_decide_eq_true rfl)
  exact c.right.ap q

theorem Regular.moveBad (s : Regular Γ E R κ l)
    (ar : Pf Γ (entry E a b) 0) (pt : Pf Γ (entry E U U) 24)
    (fail : Pf Γ (rename (three a U κ) Orders.badF) 24) :
    Hit Γ (andF (functional b) ((rename (three b U l) Orders.boundF).imp .bot)) (2^238+98) := by
  have c := applyLaw (by decide +kernel) s.bad (pad ar (by decide)) (pad pt (by decide)) s.edge
  exact c.left.ap fail

/-- The two candidate values are compared by functionality of the image graph. -/
theorem Regular.sameValue (s : Regular Γ E R κ l)
    (ar : Pf Γ (entry E a b) 0) (pt : Pf Γ (entry E x x) (2^238))
    (func : Pf Γ (functional b) (2^238+122)) (val : Pf Γ (entry b x i) 0)
    (low : Pf Γ (.mem z κ) 0) (src : Pf Γ (entry a x z) 24) :
    Pf Γ (.mem i κ) (2^238+170) := by
  have zz := s.fixed (Force.sameContext Γ) z low
  have c := applyLaw (by decide +kernel) s.row (pad ar (by decide)) pt zz
  have u : Pf Γ (entry b x z) (2^238+98) := (c.left.ap src).pf
  have f : Hit Γ (functional b) (2^238+122) := ⟨func,of_decide_eq_true rfl⟩
  have h : Hit Γ ((entry b x z).imp ((entry b x i).imp (.eq z i))) (2^238+128) :=
    ((f.atSlot x).atSlot z).atSlot i
  have eq := ((h.ap u).ap val).pf
  exact pad (ap (s.equality.mem eq (s.equality.refl κ)) low) (by decide)

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Initial
end

