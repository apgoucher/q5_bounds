import Q5Bounds.Q5.Lower.Frontend.ForcingGraphGapData
import Q5Bounds.Q5.Lower.Frontend.ForcingSignedMoves

/-! # Four entries of a single graph suffice for a result law -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Initial
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open GraphKit
open Force (Pf K get ap pad extend carry)
open Measure.Pinned (registered emptyTail)
open Measure.Pinned.Signed
open Q5Bounds.DoughertyJech.Embeddings.Relations (Basic resultF)
open private Line.rename_and from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private Measure.Pinned.Signed.fourExact Measure.Pinned.Signed.links3
  Measure.Pinned.Signed.links4 Measure.Pinned.Signed.join3 Measure.Pinned.Signed.entryDepth
  from Q5Bounds.Q5.Lower.Frontend.ForcingSignedMoves
open private GraphKit.resultDepth from Q5Bounds.Q5.Lower.GraphCertificate
variable {n m h : Nat} {Γ : List (HF.Formula n)}
  {E x y z w x' y' z' w' : Fin n} {P : HF.Formula 4}

/-- Specialize the two four-variable blocks in reverse slot order. -/
theorem applyFour (s : depth P ≤ 470)
    (law : Pf Γ (registered E (.move P)) 0)
    (l : Pf Γ (entry E x x') h) (j : Pf Γ (entry E y y') h)
    (k : Pf Γ (entry E z z') h) (a : Pf Γ (entry E w w') h) (pay : 16 ≤ h) :
    Pf Γ (Superhuge.both (rename (NameTests.four x y z w) P)
      (rename (NameTests.four x' y' z' w') P)) (h+97) := by
  have b : depth (Clause.law (.move P)) ≤ 530 :=
    (Clause.depth_law _).trans (Nat.add_le_add_right (Nat.add_le_add_right s (5*4)) 40)
  rw [registered,Measure.Pinned.Signed.fourExact] at law
  rw [Measure.Pinned.Signed.fourExact] at b
  have t := law.specialise w (capGap (b.trans (by decide)))
  have t := t.specialise z (capGap (by simp only [depth] at b ⊢; omega))
  have t := t.specialise y (capGap (by simp only [depth] at b ⊢; omega))
  have t := t.specialise x (capGap (by simp only [depth] at b ⊢; omega))
  have t := t.specialise w' (capGap (by simp only [depth] at b ⊢; omega))
  have t := t.specialise z' (capGap (by simp only [depth] at b ⊢; omega))
  have t := t.specialise y' (capGap (by simp only [depth] at b ⊢; omega))
  have t := t.specialise x' (capGap (by simp only [depth] at b ⊢; omega))
  simp only [Superhuge.both,Line.rename_and,rename,renPayload] at t
  have f : Pf Γ ((Measure.Pinned.Signed.links4 E x y z w x' y' z' w').imp
      (Superhuge.both (payload P x y z w) (payload P x' y' z' w'))) 16 := t
  have u := l.andI (Measure.Pinned.Signed.join3 j k a (by omega))
    (by simp only [price,K,Measure.Pinned.Signed.links3,depth_and,Measure.Pinned.Signed.entryDepth,emptyTail,depth]; decide)
  exact pad (ap f u) (by omega)

theorem resultMap (op : Basic) (f : Fin n → Fin m) (x y z w : Fin n) :
    rename f (resultF op x y z w) = resultF op (f x) (f y) (f z) (f w) := by
  cases op <;> rfl

theorem moveResult (op : Basic)
    (law : Pf Γ (registered E (.move (resultF op 0 1 2 3 : HF.Formula 4))) 0)
    (l : Pf Γ (entry E x x') h) (j : Pf Γ (entry E y y') h)
    (k : Pf Γ (entry E z z') h) (a : Pf Γ (entry E w w') h) (pay : 16 ≤ h)
    (p : Pf Γ (resultF op x y z w) h) : Pf Γ (resultF op x' y' z' w') (h+122) := by
  have s := GraphKit.resultDepth op
  have q := applyFour (s.trans (by decide)) law l j k a pay
  have r := q.left (capGap (by simp only [depth_and,depth,depth_rename]; omega))
  rw [resultMap,resultMap] at r
  exact pad (ap r p) (by omega)

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Initial
end
