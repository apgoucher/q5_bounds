import Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryReport
import Q5Bounds.Q5.Lower.Frontend.CodeRowUnarySelect29
import Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryWrongStep

/-! # Generalisation has one more free slot in the child

Choose zero as the unused substitution code, and request a scan above
it. The remaining six witnesses fit by projection from the two actual
headers. A failed arity equation would therefore produce a rejection.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.One
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing.Arithmetic.Test (numeralF)
open MP.Witness.Reach (Base)
open Trail (Fits Stage Small)
open Strong (Pf pad get carry)
open SetArithmetic (rename)
open MatrixEval.RejectPath.Unary (selectTest)
open private Line.rename_num from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

variable {n : Nat} {Γ : List (HF.Formula n)}
  {L Z X l D M i h k u c d v x y a r b e p q : Fin n}

theorem checked29 (A : Base Γ) (B : Bounded Γ L X i h k u)
    (data : LineData Γ X p q i h k u)
    (tag : Pf Γ (numeralF k 29) 0)
    (nv : AddSeed.Pf Γ (number v) 0) (zero : Pf Γ (numeralF v 0) 0)
    (sm : AddSeed.Pf Γ (.mem v L) 66000)
    (header : Parts Γ c b h) (body : Parts Γ a y b)
    (child : Parts Γ e r u) (payload : Parts Γ d x e) :
    Limits Γ L c d v x y a r ∧
    Fits Γ (stage.view (slots L Z X l D M i h k u c d v x y a r) selectTest) (2^237) := by
  have h₀ := header.below A B.nl (AddSeed.pad data.head (by decide)) B.head
  have h₁ := body.below A B.nl header.right h₀.2
  have h₂ := child.below A B.nl (AddSeed.pad data.payload (by decide)) B.payload
  have h₃ := payload.below A B.nl child.left h₂.1
  exact ⟨⟨smallOf A B.nl header.left h₀.1 (by decide),
            smallOf A B.nl payload.left h₃.1 (by decide),
            smallOf A B.nl (AddSeed.pad nv (by decide)) sm (by decide),
            smallOf A B.nl payload.right h₃.2 (by decide),
            smallOf A B.nl body.right h₁.2 (by decide),
            smallOf A B.nl body.left h₁.1 (by decide),
            smallOf A B.nl child.right h₂.2 (by decide)⟩,
         select29 A data.head data.label data.payload tag nv zero header body child payload⟩

theorem bad29 (A : Base Γ) (B : Bounded Γ L X i h k u)
    (data : LineData Γ X p q i h k u)
    (tag : Pf Γ (numeralF k 29) 0)
    (nv : AddSeed.Pf Γ (number v) 0) (zero : Pf Γ (numeralF v 0) 0)
    (sm : AddSeed.Pf Γ (.mem v L) 0)
    (header : Parts Γ c b h) (body : Parts Γ a y b)
    (child : Parts Γ e r u) (payload : Parts Γ d x e)
    (no : Pf Γ ((successor c d).imp .bot) 0) :
    Pf Γ (bad MatrixEval.RejectPath.Unary.bad L Z X l D M i h k u) (2^238+4096) := by
  obtain ⟨lim,sel⟩ := checked29 (Z:=Z) (l:=l) (D:=D) (M:=M)
    A B data tag nv zero (AddSeed.pad sm (by decide)) header body child payload
  exact shapeSmall lim sel (wrong29 A data.label tag no)

theorem successor29 {f : Fin 17 → Fin n} (A : Base Γ)
    (test : Tester MatrixEval.RejectPath.Unary.bad Γ f)
    (tag : Pf Γ (numeralF (f 5) 29) 0)
    (nv : Pf Γ (number v) 0) (zero : Pf Γ (empty v) 0)
    (header : Parts Γ c b (f 6)) (body : Parts Γ a y b)
    (child : Parts Γ e r (f 4)) (payload : Parts Γ d x e) :
    Pf Γ (successor c d) (2^238+8210) := by
  let R := (successor c d).imp .bot
  let j := Force.addContext Γ R
  have no : Pf (R::Γ) R 0 := get List.mem_cons_self
  have denied : Pf (R::Γ) .bot (2^238+4096+4096) := by
    refine test.run (z:=v) j (Strong.extra R nv).arithmetic ?_
    intro m Δ g k L Z l D M B data sm
    let j' := Force.comp j k
    have t := carry j' tag
    rw [Line.rename_num] at t
    have z : Pf Δ (numeralF (g v) 0) 0 := by
      rw [numeralF]
      exact carry j' zero
    exact bad29 (A.map j') B data t (MP.numMap j' nv).arithmetic z sm (header.map j')
      (body.map j') (child.map j') (payload.map j') (carry k no)
  exact denied.impI.classical.enlarge (of_decide_eq_true rfl) (by decide)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.One
end
