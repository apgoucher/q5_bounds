import Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryLiteral
import Q5Bounds.Q5.Lower.SubstUnaryReject

/-! # Selecting a free-substitution node

The vector occupies the first field of the payload. The premise and
its header are read from the second field using the same registers.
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

private def generalize : P :=
  match selectTest with
  | .either g _ => g
  | q => q

private def weaken : P :=
  match selectTest with
  | .either _ (.either w _) => w
  | q => q

theorem select31 (A : Base Γ)
    (nh : Pf Γ (number h) 0) (nk : Pf Γ (number k) 0) (nu : Pf Γ (number u) 0)
    (tag : Strong.Pf Γ (numeralF k 31) 0)
    (header : Parts Γ c y h) (outer : Parts Γ v b u)
    (child : Parts Γ e r b) (payload : Parts Γ d x e) :
    Fits Γ (stage.view (slots L Z X l D M i h k u c d v x y a r) selectTest) (2^237) := by
  let f := slots L Z X l D M i h k u c d v x y a r
  have hd : Tree Γ stage.slots f stage.reg (.bin .pair (.var 9) (.var 21)) h 1 :=
    .node (pad nh (by decide)) header.eq
      (.reg ⟨.there (.there (.there (.there (.there (.there .here))))),rfl,rfl⟩ (pad header.left (by decide)))
      (.reg ⟨.there (.there .here),rfl,rfl⟩ (pad header.right (by decide)))
  have ch : Tree Γ stage.slots f stage.reg
      (.bin .pair (.var 12) (.bin .pair (.bin .pair (.var 10) (.var 13)) (.var 23))) u 3 :=
    .node (pad nu (by decide)) outer.eq
      (.reg ⟨.there (.there (.there (.there .here))),rfl,rfl⟩ (pad outer.left (by decide)))
      (.node (pad outer.right (by decide)) child.eq
        (.node (pad child.left (by decide)) payload.eq
          (.reg ⟨.there (.there (.there (.there (.there .here)))),rfl,rfl⟩ (pad payload.left (by decide)))
          (.reg ⟨.there (.there (.there .here)),rfl,rfl⟩ (pad payload.right (by decide))))
        (.reg ⟨.here,rfl,rfl⟩ (pad child.right (by decide))))
  have hp := Tree.checkVar (t:=stage) (f:=f) (j:=6) A
    ⟨.there (.there (.there (.there (.there (.there (.there (.there (.there .here)))))))),rfl,rfl⟩
    (pad nh (by decide)) hd (by decide)
  have cp := Tree.checkVar (t:=stage) (f:=f) (j:=8) A
    ⟨.there (.there (.there (.there (.there (.there (.there .here)))))),rfl,rfl⟩
    (pad nu (by decide)) ch (by decide)
  have kt : Fits Γ (stage.view f (.eq (.var 7) (.lit 31))) (2^230) :=
    tagLiteral A 31 (by decide) nk tag
  exact (Stage.right generalize (Stage.right weaken (Stage.both kt (Stage.both hp cp)))).pad
    (by decide)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.One
end
