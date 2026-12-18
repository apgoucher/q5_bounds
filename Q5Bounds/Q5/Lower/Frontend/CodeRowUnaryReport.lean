import Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryRegisters
import Q5Bounds.Q5.Lower.Frontend.CodeRowTesterReady

/-! # A shared rejection test for the three unary branches

All seven witnesses come from the line under consideration. The table
used to refute a transfer can be chosen before the scanner supplies its
limit. Only the upper bound on this table has to be fixed at that cut.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.One
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open MatrixEval (P)
open Trail (Fits Stage Small)
open Trail.Loaded (loaded)
open MP.Witness.Reach (Base)
open Strong (Pf pad)
open private Probe.localUnary from Q5Bounds.Q5.Lower.Frontend.CodeRowTransferReport
variable {n : Nat} {Γ : List (HF.Formula n)}
  {L Z X l D M i h k u c d v x y a r : Fin n}

structure Limits (Γ : List (HF.Formula n)) (L c d v x y a r : Fin n) : Prop where
  arity : Small Γ L c (2^230)
  count : Small Γ L d (2^230)
  terms : Small Γ L v (2^230)
  source : Small Γ L x (2^230)
  target : Small Γ L y (2^230)
  aux : Small Γ L a (2^230)
  tail : Small Γ L r (2^230)

private theorem packet (lim : Limits Γ L c d v x y a r)
    (sel : Fits Γ (stage.view (slots L Z X l D M i h k u c d v x y a r)
      MatrixEval.RejectPath.Unary.selectTest) (2^237))
    (reason : Fits Γ (stage.view (slots L Z X l D M i h k u c d v x y a r)
      (.either (.neg MatrixEval.RejectPath.Unary.shapeTest) MatrixEval.RejectPath.Unary.missing)) (2^238+24)) :
    Pf Γ (bad MatrixEval.RejectPath.Unary.bad L Z X l D M i h k u) (2^238+4096) := by
  let σ := pack u k h i M D l L Z X
  let q := MatrixEval.RejectPath.Unary.inspect
  have body := Stage.both sel reason
  have H : loaded.Limit σ L :=
    ((((Trail.onPath L Z X l D M).push i 5).push h 6).push k 7).push u 8
  have e := H.push c 9
  have f := e.push d 10
  have g := f.push v 12
  have j := g.push x 13
  have m := j.push y 21
  have t₇ := Stage.pick (j:=23) (p:=q) (m.push a 22) lim.tail body
  have t₆ := Stage.pick (j:=22) (p:=.ex 23 q) m lim.aux t₇
  have t₅ := Stage.pick (j:=21) (p:=.ex 22 (.ex 23 q)) j lim.target t₆
  have t₄ := Stage.pick (j:=13) (p:=.ex 21 (.ex 22 (.ex 23 q))) g lim.source t₅
  have t₃ := Stage.pick (j:=12) (p:=.ex 13 (.ex 21 (.ex 22 (.ex 23 q)))) f lim.terms t₄
  have t₂ := Stage.pick (j:=10) (p:=.ex 12 (.ex 13 (.ex 21 (.ex 22 (.ex 23 q))))) e lim.count t₃
  have t₁ := Stage.pick (j:=9) (p:=.ex 10 (.ex 12 (.ex 13 (.ex 21 (.ex 22 (.ex 23 q))))))
    H lim.arity t₂
  have w : Fits Γ (bad MatrixEval.RejectPath.Unary.bad L Z X l D M i h k u) (2^238+4096) :=
    t₁.pad (by decide)
  apply w
  have ready : Trail.Prepared loaded :=
    (((((((Trail.Prepared.start.push 2).push 3).push 4).push 5).push 6).push 7).push 8)
  have costs := Probe.localUnary
  unfold Trail.Local at costs
  exact (ready.bound σ MatrixEval.RejectPath.Unary.bad).trans (by omega)

theorem sendSmall (lim : Limits Γ L c d v x y a r)
    (sel : Fits Γ (stage.view (slots L Z X l D M i h k u c d v x y a r)
      MatrixEval.RejectPath.Unary.selectTest) (2^237))
    (miss : Fits Γ (stage.view (slots L Z X l D M i h k u c d v x y a r)
      MatrixEval.RejectPath.Unary.missing) (2^238)) :
    Pf Γ (bad MatrixEval.RejectPath.Unary.bad L Z X l D M i h k u) (2^238+4096) :=
  packet lim sel ((Stage.right (.neg MatrixEval.RejectPath.Unary.shapeTest) miss).pad (by decide))

theorem shapeSmall (lim : Limits Γ L c d v x y a r)
    (sel : Fits Γ (stage.view (slots L Z X l D M i h k u c d v x y a r)
      MatrixEval.RejectPath.Unary.selectTest) (2^237))
    (wrong : Fits Γ (stage.view (slots L Z X l D M i h k u c d v x y a r)
      (.neg MatrixEval.RejectPath.Unary.shapeTest)) (2^238)) :
    Pf Γ (bad MatrixEval.RejectPath.Unary.bad L Z X l D M i h k u) (2^238+4096) :=
  packet lim sel ((Stage.left MatrixEval.RejectPath.Unary.missing wrong).pad (by decide))

theorem send (lim : Limits Γ L c d v x y a r)
    (sel : Fits Γ (stage.view (slots L Z X l D M i h k u c d v x y a r)
      MatrixEval.RejectPath.Unary.selectTest) (2^237))
    (miss : Fits Γ (stage.view (slots L Z X l D M i h k u c d v x y a r)
      MatrixEval.RejectPath.Unary.missing) (2^238)) :
    Pf Γ (bad MatrixEval.RejectPath.Unary.bad L Z X l D M i h k u) (2^239) :=
  pad (sendSmall lim sel miss) (by decide)

theorem shape (lim : Limits Γ L c d v x y a r)
    (sel : Fits Γ (stage.view (slots L Z X l D M i h k u c d v x y a r)
      MatrixEval.RejectPath.Unary.selectTest) (2^237))
    (wrong : Fits Γ (stage.view (slots L Z X l D M i h k u c d v x y a r)
      (.neg MatrixEval.RejectPath.Unary.shapeTest)) (2^238)) :
    Pf Γ (bad MatrixEval.RejectPath.Unary.bad L Z X l D M i h k u) (2^239) :=
  pad (shapeSmall lim sel wrong) (by decide)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.One
end
