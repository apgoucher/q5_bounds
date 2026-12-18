import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicSpecialBridge
import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicChecked

/-! # Closing the two matrices from a substitution comparison

The original witness registers x and y occupy slots 0 and 1. Slot 3
holds the quantified subformula, on the left for specialisation and
on the right for existential introduction.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special
open Q5Bounds.Q5.Lower
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_ex depth_rename)
open Strong (Pf pad get ap extra fit room carry)
open HistoryAgreement.Graph (Ground)
open DecoderArithmetic (Build done)
open Source.Forcing.Arithmetic.Test (numeralF)
open Children (up bindSlots)
open MP (sat satDepth satMap)
open Recognize (site)
open MatrixEval.RejectPath
open private Line.rename_ex Line.rename_and Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d j : Nat} {Γ : List (HF.Formula n)}
  {U D T σ τ x y a l v : Fin n} {f : Fin 17 → Fin n}

private theorem someLaw (A : MP.Witness.Reach.Base Γ) (G : Ground Γ U)
    (live : Pf Γ (.mem σ U) 8192) (na : Pf Γ (number l) 512)
    (h : UnaryAt Γ 10 l y) :
    Pf Γ ((Gate.atSomeStack U D y σ).imp (sat U D l σ)) (2^233+24) := by
  obtain ⟨_,nt,ny,tag,outer⟩ := h
  have w := Gate.existential (D:=D) A G live na (pad nt (by decide)) (pad ny (by decide))
    tag outer
  have b : price (Propositional.law (sat U D l σ) (Gate.atSomeStack U D y σ)) ≤ Strong.K := by
    have s := Gate.atSomeStackSize U D y σ
    apply fit
    simp only [Propositional.law,depth_and,depth,satDepth]
    omega
  exact w.right b

private theorem bind {i : Nat} (hi : i < 7)
    (matrix : Build Γ (rename (witnesses f x y l) (Quantified.matrix i))
      Strong.K (2^234+48)) :
    Pf Γ (rename (f ∘ up 7) (bindSlots 8 (Quantified.matrix i))) (2^235) := by
  have bound := (Quantified.checkedMatrix i hi).bound
  have cost : price (rename (witnesses f x y l) (Quantified.matrix i)) ≤ Strong.K := by
    rw [price,depth_rename]
    unfold Strong.K
    omega
  have g := Quantified.introMatrix i hi _ (matrix cost)
  rw [inherited] at g
  exact pad g (by decide)

variable {ps : List (HF.Formula 5)} {X Y Z W : Fin n}

theorem at20 (h : Transfer ps 20) (e : Force.extend f seeded Γ) (paid : Paid Γ ps) (test : Tester Inst.bad Γ f)
    (tag : Pf Γ (numeralF (f 5) 20) 0)
    (p : Read Γ X Y Z W (Pattern.logical 20) (f 10))
    (val : Pf Γ (Term.total (f (site 4)) (f 4) (f 9)) (2^232)) :
    Pf Γ (rename (f ∘ up 7) (bindSlots 8 (Quantified.matrix 0))) (2^235) := by
  change Read Γ X Y Z W (.node (.lit 7) (.node (.node (.lit 9) .x) .y)) (f 10) at p
  obtain ⟨l,y,outer,left,right⟩ := p.impOut
  obtain ⟨x,inner,node⟩ := left.unaryOut
  have A := lookupBase.map e
  have G := decoderGround.map e
  have live : Pf Γ (.mem (f 9) (f (site 2))) 8192 := carry e liveAssignment
  have a := Distribution.impLaw (D:=f (site 3)) A G live (MP.numMap e rootNum) outer
  have b := (Distribution.allLaw (D:=f (site 3)) A G live outer.left inner).1
  rw [node.xEq] at b
  rw [right.yEq] at a
  have c := fromTerm h e paid test tag (x:=X) (y:=Y) ⟨Z,W,p⟩ val
  apply bind (x:=X) (y:=Y) (l:=l) (by decide)
  rw [leftMatrix]
  exact (done a).and ((done b).and (done c))

theorem at23 (h : Transfer ps 23) (e : Force.extend f seeded Γ) (paid : Paid Γ ps) (test : Tester Inst.bad Γ f)
    (tag : Pf Γ (numeralF (f 5) 23) 0)
    (p : Read Γ X Y Z W (Pattern.logical 23) (f 10))
    (val : Pf Γ (Term.total (f (site 4)) (f 4) (f 9)) (2^232)) :
    Pf Γ (rename (f ∘ up 7) (bindSlots 8 (Quantified.matrix 3))) (2^235) := by
  change Read Γ X Y Z W (.node (.lit 7) (.node .x (.node (.lit 10) .y))) (f 10) at p
  obtain ⟨x,l,outer,left,right⟩ := p.impOut
  obtain ⟨y,inner,node⟩ := right.unaryOut
  have A := lookupBase.map e
  have G := decoderGround.map e
  have live : Pf Γ (.mem (f 9) (f (site 2))) 8192 := carry e liveAssignment
  have a := Distribution.impLaw (D:=f (site 3)) A G live (MP.numMap e rootNum) outer
  have b := someLaw (D:=f (site 3)) A G live outer.right inner
  rw [left.xEq] at a
  rw [node.yEq] at b
  have c := fromTerm h e paid test tag (x:=X) (y:=Y) ⟨Z,W,p⟩ val
  apply bind (x:=X) (y:=Y) (l:=l) (by decide)
  rw [rightMatrix]
  exact (done a).and ((done b).and (done c))

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special
end
