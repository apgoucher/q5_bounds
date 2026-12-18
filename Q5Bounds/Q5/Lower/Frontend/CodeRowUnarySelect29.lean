import Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryLiteral
import Q5Bounds.Q5.Lower.SubstUnaryReject

/-! # Selecting the generalisation line in the syntax scanner

The conclusion header contains a binder with body y. The first
component of the premise is itself a header with formula x. The
comparison does not inspect either of those two formula codes.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.One
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing.Arithmetic.Test (numeralF)
open AddSeed (Pf pad)
open MP.Witness.Reach (Base)
open MatrixEval (P)
open MatrixEval.RejectPath.Unary (selectTest)
open Trail (Fits Stage)
open Calc (Tree)
variable {n : Nat} {Γ : List (HF.Formula n)}
  {L Z X l D M i h k u c d v x y a r b e : Fin n}

private def others : P :=
  match selectTest with
  | .either _ rest => rest
  | q => q

theorem select29 (A : Base Γ)
    (nh : Pf Γ (number h) 0) (nk : Pf Γ (number k) 0) (nu : Pf Γ (number u) 0)
    (tag : Strong.Pf Γ (numeralF k 29) 0)
    (nv : Pf Γ (number v) 0) (zero : Strong.Pf Γ (numeralF v 0) 0)
    (header : Parts Γ c b h) (body : Parts Γ a y b)
    (child : Parts Γ e r u) (payload : Parts Γ d x e) :
    Fits Γ (stage.view (slots L Z X l D M i h k u c d v x y a r) selectTest) (2^237) := by
  let f := slots L Z X l D M i h k u c d v x y a r
  have hd : Tree Γ stage.slots f stage.reg
      (.bin .pair (.var 9) (.bin .pair (.var 22) (.var 21))) h 2 :=
    .node (pad nh (by decide)) header.eq
      (.reg ⟨.there (.there (.there (.there (.there (.there (.here)))))),rfl,rfl⟩ (pad header.left (by decide)))
      (.node (pad header.right (by decide)) body.eq
        (.reg ⟨.there (.here),rfl,rfl⟩ (pad body.left (by decide)))
        (.reg ⟨.there (.there (.here)),rfl,rfl⟩ (pad body.right (by decide))))
  have ch : Tree Γ stage.slots f stage.reg
      (.bin .pair (.bin .pair (.var 10) (.var 13)) (.var 23)) u 2 :=
    .node (pad nu (by decide)) child.eq
      (.node (pad child.left (by decide)) payload.eq
        (.reg ⟨.there (.there (.there (.there (.there (.here))))),rfl,rfl⟩ (pad payload.left (by decide)))
        (.reg ⟨.there (.there (.there (.here))),rfl,rfl⟩ (pad payload.right (by decide))))
      (.reg ⟨.here,rfl,rfl⟩ (pad child.right (by decide)))
  have hp := Tree.checkVar (t:=stage) (f:=f) (j:=6) A
    ⟨.there (.there (.there (.there (.there (.there (.there (.there (.there (.here))))))))),rfl,rfl⟩ (pad nh (by decide)) hd (by decide)
  have cp := Tree.checkVar (t:=stage) (f:=f) (j:=8) A
    ⟨.there (.there (.there (.there (.there (.there (.there (.here))))))),rfl,rfl⟩ (pad nu (by decide)) ch (by decide)
  have kt : Fits Γ (stage.view f (.eq (.var 7) (.lit 29))) (2^230) :=
    tagLiteral A 29 (by decide) nk tag
  have vz : Fits Γ (stage.view f (.eq (.var 12) (.lit 0))) (2^230) :=
    zeroLiteral A nv zero
  exact (Stage.left others (Stage.both kt (Stage.both hp (Stage.both cp vz)))).pad (by decide)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.One
end
