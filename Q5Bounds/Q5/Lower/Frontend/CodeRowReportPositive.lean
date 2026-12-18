import Q5Bounds.Q5.Lower.Frontend.CodeRowLimitedTreeCheck
import Q5Bounds.Q5.Lower.Frontend.CodeRowReportAssembleAtoms

/-! # The positive header and payload comparisons of badMP

Read the actual registers after the seven witness choices. The two
positive tests have depth one and three in the pair expression tree.
The latter uses the four given equations at their common outputs. -/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Assembly
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction DecoderArithmetic
open AddSeed (Pf pad)
open MP.Witness.Reach (Base)
open Trail (Fits)
open Calc (Tree)
variable {n : Nat} {Γ : List (HF.Formula n)}
  {L Z X l D M i h k v U A J B p G q H r s : Fin n}

theorem positiveHeader (base : Base Γ) (nh : Pf Γ (number h) 0) (a : Parts Γ U A h) :
    Fits Γ (stage.view (slots L Z X l D M i h k v U A J B p G q) header) (2^237) := by
  have t : Tree Γ stage.slots (slots L Z X l D M i h k v U A J B p G q) stage.reg
      (.bin .pair (.var 9) (.var 10)) h 1 :=
    .node (pad nh (by decide)) a.eq
      (.reg ⟨.there (.there (.there (.there (.there (.there (.here)))))),rfl,rfl⟩ (pad a.left (by decide)))
      (.reg ⟨.there (.there (.there (.there (.there (.here))))),rfl,rfl⟩ (pad a.right (by decide)))
  exact (Tree.checkVar (t:=stage) (j:=6) base
    ⟨.there (.there (.there (.there (.there (.there (.there (.there (.there (.here))))))))),rfl,rfl⟩ (pad nh (by decide)) t (by decide)).pad (by decide)

theorem positivePayload (base : Base Γ) (nv : Pf Γ (number v) 0)
    (o : Parts Γ r s v) (a : Parts Γ H p r) (b : Parts Γ J B H) (c : Parts Γ G q s) :
    Fits Γ (stage.view (slots L Z X l D M i h k v U A J B p G q) payload) (2^237) := by
  let f := slots L Z X l D M i h k v U A J B p G q
  have left : Tree Γ stage.slots f stage.reg
      (.bin .pair (.bin .pair (.var 11) (.var 12)) (.var 13)) r 2 :=
    .node (pad o.left (by decide)) a.eq
      (.node (pad a.left (by decide)) b.eq
        (.reg ⟨.there (.there (.there (.there (.here)))),rfl,rfl⟩ (pad b.left (by decide)))
        (.reg ⟨.there (.there (.there (.here))),rfl,rfl⟩ (pad b.right (by decide))))
      (.reg ⟨.there (.there (.here)),rfl,rfl⟩ (pad a.right (by decide)))
  have right : Tree Γ stage.slots f stage.reg (.bin .pair (.var 14) (.var 15)) s 2 :=
    .node (pad o.right (by decide)) c.eq
      (.reg ⟨.there (.here),rfl,rfl⟩ (pad c.left (by decide)))
      (.reg ⟨.here,rfl,rfl⟩ (pad c.right (by decide)))
  have t := Tree.node (pad nv (by decide)) o.eq left right
  exact (Tree.checkVar (t:=stage) (j:=8) base
    ⟨.there (.there (.there (.there (.there (.there (.there (.here))))))),rfl,rfl⟩ (pad nv (by decide)) t (by decide)).pad (by decide)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Assembly
end
