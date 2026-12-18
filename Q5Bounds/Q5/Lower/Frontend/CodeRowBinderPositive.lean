import Q5Bounds.Q5.Lower.Frontend.CodeRowBinderFields
import Q5Bounds.Q5.Lower.Frontend.CodeRowLimitedTreeCheck
import Q5Bounds.Q5.Lower.Frontend.CodeRowBinderChecks

/-! # Positive comparisons at the eight-register binder stage

Both pair trees have height three. The header associates to the right.
The premise instead takes its last register as the outer right child.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Binder
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open AddSeed (Pf pad)
open MP.Witness.Reach (Base)
open Trail (Fits)
open Calc (Tree)

variable {n : Nat} {Γ : List (HF.Formula n)}
  {L Z X l D M i h k v c a t y u d j b r s p w : Fin n}

theorem positive (A : Base Γ) (nh : Pf Γ (number h) 0) (nv : Pf Γ (number v) 0)
    (z : Fields Γ h v c a t y u d j b r s p w) :
    Fits Γ (stage.view (slots L Z X l D M i h k v c t u d j b p w) header) (2^237) ∧
    Fits Γ (stage.view (slots L Z X l D M i h k v c t u d j b p w) premise) (2^237) := by
  let f := slots L Z X l D M i h k v c t u d j b p w
  constructor
  · have cert : Tree Γ stage.slots f stage.reg
        (.bin .pair (.var 9) (.bin .pair (.var 10) (.bin .pair (.var 11) (.var 12)))) h 3 :=
      .node (pad nh (by decide)) z.header.eq
        (.reg ⟨.there (.there (.there (.there (.there (.there (.there (.here))))))),rfl,rfl⟩ (pad z.header.left (by decide)))
        (.node (pad z.header.right (by decide)) z.outer.eq
          (.reg ⟨.there (.there (.there (.there (.there (.there (.here)))))),rfl,rfl⟩ (pad z.outer.left (by decide)))
          (.node (pad z.outer.right (by decide)) z.body.eq
            (.reg ⟨.there (.there (.there (.there (.there (.here))))),rfl,rfl⟩ (pad z.body.left (by decide)))
            (.reg ⟨.there (.there (.there (.there (.here)))),rfl,rfl⟩ (pad z.body.right (by decide)))))
    exact (Tree.checkVar (t:=stage) (j:=6) A
      ⟨.there (.there (.there (.there (.there (.there (.there (.there (.there (.there (.here)))))))))),rfl,rfl⟩
      (pad nh (by decide)) cert (by decide)).pad (by decide)
  · have cert : Tree Γ stage.slots f stage.reg
        (.bin .pair (.bin .pair (.var 13) (.bin .pair (.var 14) (.var 15))) (.var 16)) v 3 :=
      .node (pad nv (by decide)) z.payload.eq
        (.node (pad z.payload.left (by decide)) z.child.eq
          (.reg ⟨.there (.there (.there (.here))),rfl,rfl⟩ (pad z.child.left (by decide)))
          (.node (pad z.child.right (by decide)) z.inner.eq
            (.reg ⟨.there (.there (.here)),rfl,rfl⟩ (pad z.inner.left (by decide)))
            (.reg ⟨.there (.here),rfl,rfl⟩ (pad z.inner.right (by decide)))))
        (.reg ⟨.here,rfl,rfl⟩ (pad z.payload.right (by decide)))
    exact (Tree.checkVar (t:=stage) (j:=8) A
      ⟨.there (.there (.there (.there (.there (.there (.there (.there (.here)))))))),rfl,rfl⟩
      (pad nv (by decide)) cert (by decide)).pad (by decide)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Binder
end
