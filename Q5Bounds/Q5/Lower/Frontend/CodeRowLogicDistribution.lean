import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicDistributionMap

/-! # Distribution of universal quantification over implication

The left premise is read at its original address under every new
stack. Both occurrences of each abstracted variable read the same
register. Thus all six deductions use one assignment of witnesses.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open MatrixEval.RejectPath (Pattern)
open MP.Witness.Reach (Base)
open Strong (Pf pad fit)
open SetArithmetic (rename)
open GraphKit (depth depth_and)
open HistoryAgreement.Graph (Ground)
open MP (sat satDepth)
open Propositional (law combine)
variable {n d k : Nat} {Γ : List (HF.Formula n)} {X Y Z W U D x y t z a b c σ : Fin n}
    {p q : Pattern}

open Distribution (test witnesses matrixMap inherited impLaw allLaw)
open MP.Witness.Reach (Base)
open DecoderArithmetic (Build done)
open Children (up bindSlots)

private theorem six {p q u v w r : HF.Formula n}
    (hp : Pf Γ p (2^233+24)) (hq : Pf Γ q (2^233+24)) (hu : Pf Γ u (2^233+24))
    (hv : Pf Γ v (2^233+24)) (hw : Pf Γ w (2^233+24)) (hr : Pf Γ r (2^234)) :
    Build Γ (andF p (andF q (andF u (andF v (andF w r))))) Strong.K (2^234+120) :=
  (done hp).and ((done hq).and ((done hu).and ((done hv).and ((done hw).and (done hr)))))

theorem distribution {f : Fin 17 → Fin n}
    (h : Read Γ X Y Z W (Pattern.logical 21) (f 10)) (A : Base Γ)
    (G : Ground Γ (f (Recognize.site 2))) (live : Pf Γ (.mem (f 9) (f (Recognize.site 2))) 8192)
    (num : Pf Γ (number (f 10)) 512) :
    Pf Γ (rename (f ∘ up 7) (bindSlots 8 (Quantified.matrix 1))) (2^235) := by
  change Read Γ X Y Z W (.node (.lit 7) (.node
    (.node (.lit 9) (.node (.lit 7) (.node .x .y)))
    (.node (.lit 7) (.node (.node (.lit 9) .x) (.node (.lit 9) .y))))) (f 10) at h
  obtain ⟨l,r,root,left,right⟩ := h.impOut
  obtain ⟨i,first,inner⟩ := left.unaryOut
  obtain ⟨b,c,second,allX,allY⟩ := right.impOut
  obtain ⟨x,y,m,hx,hy⟩ := inner.impOut
  obtain ⟨u,allB,hu⟩ := allX.unaryOut
  obtain ⟨v,allC,hv⟩ := allY.unaryOut
  rw [hu.xEq] at allB
  rw [hv.yEq] at allC
  rw [hx.xEq,hy.yEq] at m
  let D := f (Recognize.site 3)
  let ρ := witnesses f X Y i l r b c
  have node := impLaw (D:=D) A G live num root
  have branch := impLaw (D:=D) A G live root.right second
  have intro := (allLaw (D:=D) A G live root.left first).1
  have take := (allLaw (D:=D) A G live second.left allB).1
  have give := (allLaw (D:=D) A G live second.right allC).2
  have step : Pf Γ (Gate.allImp (f (Recognize.site 2)) D i X Y (f 9)) (2^234) := by
    obtain ⟨_,_,nx,ny,tag,outer,body⟩ := m
    exact Gate.stackImp A G live first.child (pad nx (by decide)) (pad ny (by decide))
      tag outer body
  have matrix : Build Γ (rename ρ (Quantified.matrix 1)) Strong.K (2^234+120) := by
    rw [matrixMap]
    exact six node branch intro take give step
  have bound := (Quantified.checkedMatrix 1 (by decide)).bound
  have cost : price (rename ρ (Quantified.matrix 1)) ≤ Strong.K := by
    rw [price,GraphKit.depth_rename]
    unfold Strong.K
    omega
  have last := Quantified.introMatrix 1 (by decide) ρ (matrix cost)
  rw [Distribution.inherited] at last
  exact pad last (by decide)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic
end
