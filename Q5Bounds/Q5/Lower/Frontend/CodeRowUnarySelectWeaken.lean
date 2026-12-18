import Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryLiteral
import Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryNumbers

/-! # The weakening branch of the unary scanner

The arity of the conclusion is supplied to both arity registers, so
their equality is reflexive. The premise code contains the arity of
the old formula, which the separate shape test examines.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.One
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing.Arithmetic.Test (numeralF)
open MP.Witness.Reach (Base)
open Trail (Fits Stage)
open Calc (Tree)
open AddSeed (Pf pad)

variable {n : Nat} {Γ : List (HF.Formula n)}
  {L Z X l D M i h k u c d v x y a r q : Fin n}

open MatrixEval (P E)
open MatrixEval.RejectPath.Unary (selectTest)
open MatrixEval.Coding (pair)

private def test30 : P :=
  .both (.eq (.var 7) (.lit 30)) <| .both (.eq (.var 6) (pair (E.var 9) (.var 13))) <|
  .both (.eq (.var 8) (pair (pair (E.var 22) (.var 21)) (.var 23))) <|
  .both (.eq (.var 10) (.var 9)) (.eq (.var 12) (.lit 0))

private theorem header30 (A : Base Γ) (nh : Pf Γ (number h) 0)
    (header : Parts Γ c x h) :
    Fits Γ (stage.view (slots L Z X l D M i h k u c c v x y a r)
      (.eq (.var 6) (pair (E.var 9) (.var 13)))) (2^230) := by
  let f := slots L Z X l D M i h k u c c v x y a r
  have t : Tree Γ stage.slots f stage.reg (.bin .pair (.var 9) (.var 13)) h 1 :=
    .node (pad nh (by decide)) header.eq
      (.reg ⟨.there (.there (.there (.there (.there (.there .here))))),rfl,rfl⟩
        (pad header.left (by decide)))
      (.reg ⟨.there (.there (.there .here)),rfl,rfl⟩ (pad header.right (by decide)))
  exact Tree.checkVar (t:=stage) (j:=6) A
    ⟨.there (.there (.there (.there (.there (.there (.there (.there (.there .here)))))))),rfl,rfl⟩
    (pad nh (by decide)) t (by decide)

private theorem body30 (A : Base Γ) (nu : Pf Γ (number u) 0)
    (child : Parts Γ a y q) (payload : Parts Γ q r u) :
    Fits Γ (stage.view (slots L Z X l D M i h k u c c v x y a r)
      (.eq (.var 8) (pair (pair (E.var 22) (.var 21)) (.var 23)))) (2^230) := by
  let f := slots L Z X l D M i h k u c c v x y a r
  have t : Tree Γ stage.slots f stage.reg
      (.bin .pair (.bin .pair (.var 22) (.var 21)) (.var 23)) u 2 :=
    .node (pad nu (by decide)) payload.eq
      (.node (pad payload.left (by decide)) child.eq
        (.reg ⟨.there .here,rfl,rfl⟩ (pad child.left (by decide)))
        (.reg ⟨.there (.there .here),rfl,rfl⟩ (pad child.right (by decide))))
      (.reg ⟨.here,rfl,rfl⟩ (pad payload.right (by decide)))
  exact Tree.checkVar (t:=stage) (j:=8) A
    ⟨.there (.there (.there (.there (.there (.there (.there .here)))))),rfl,rfl⟩
    (pad nu (by decide)) t (by decide)

private theorem same30 (A : Base Γ) (nc : Pf Γ (number c) 48) :
    Fits Γ (stage.view (slots L Z X l D M i h k u c c v x y a r)
      (.eq (.var 10) (.var 9))) (2^230) := by
  let f := slots L Z X l D M i h k u c c v x y a r
  have t : Tree Γ stage.slots f stage.reg (.var 9) c 0 :=
    .reg ⟨.there (.there (.there (.there (.there (.there .here))))),rfl,rfl⟩ (pad nc (by decide))
  exact Tree.checkVar (t:=stage) (j:=10) A
    ⟨.there (.there (.there (.there (.there .here)))),rfl,rfl⟩
    (pad nc (by decide)) t (by decide)

private theorem choose30 {f : Fin 17 → Fin n}
    (u : Fits Γ (stage.view f test30) (2^236)) :
    Fits Γ (stage.view f selectTest) (2^237) := by
  unfold selectTest
  refine Fits.pad (Stage.right _ (Stage.left _ u)) (by decide)

theorem select30 (A : Base Γ) (nh : Pf Γ (number h) 0) (nk : Pf Γ (number k) 0)
    (nu : Pf Γ (number u) 0) (tag : Strong.Pf Γ (numeralF k 30) 0)
    (nv : Pf Γ (number v) 0) (zero : Strong.Pf Γ (numeralF v 0) 0)
    (header : Parts Γ c x h) (child : Parts Γ a y q) (payload : Parts Γ q r u) :
    Fits Γ (stage.view (slots L Z X l D M i h k u c c v x y a r) selectTest) (2^237) := by
  apply choose30
  let f := slots L Z X l D M i h k u c c v x y a r
  have t : Fits Γ (stage.view f (.eq (.var 7) (.lit 30))) (2^230) :=
    tagLiteral A 30 (by decide) nk tag
  have z : Fits Γ (stage.view f (.eq (.var 12) (.lit 0))) (2^230) :=
    zeroLiteral A nv zero
  have b := Stage.both t (Stage.both (header30 A nh header) (Stage.both
    (body30 A nu child payload) (Stage.both (same30 A header.left) z)))
  exact b.pad (by decide)
end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.One
end
