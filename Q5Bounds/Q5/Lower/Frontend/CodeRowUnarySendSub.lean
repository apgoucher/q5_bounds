import Q5Bounds.Q5.Lower.Frontend.CodeRowUnarySelectSub
import Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryReport

/-! # Testing substitution at the search limit

Each field of the substitution line lies below the limit chosen by the scanner.
The auxiliary register is unused at tag 31, so the vector can fill both slots.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.One
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing.Arithmetic.Test (numeralF)
open MP.Witness.Reach (Base)
open Trail (Fits)
open AddSeed (pad)
variable {n : Nat} {Γ : List (HF.Formula n)}
  {L Z X l D M i h k u c d v x y r b e w w' : Fin n}

theorem limits31 (A : Base Γ) (lim : Bounded Γ L X i h k u)
    (line : LineData Γ X w w' i h k u)
    (header : Parts Γ c y h) (outer : Parts Γ v b u)
    (child : Parts Γ e r b) (payload : Parts Γ d x e) :
    Limits Γ L c d v x y v r := by
  have hd := header.below A lim.nl (pad line.head (by decide)) lim.head
  have ot := outer.below A lim.nl (pad line.payload (by decide)) lim.payload
  have ch := child.below A lim.nl outer.right ot.2
  have pl := payload.below A lim.nl child.left ch.1
  have vec := smallOf A lim.nl outer.left ot.1 (by decide)
  exact ⟨smallOf A lim.nl header.left hd.1 (by decide),
    smallOf A lim.nl payload.left pl.1 (by decide), vec,
    smallOf A lim.nl payload.right pl.2 (by decide),
    smallOf A lim.nl header.right hd.2 (by decide), vec,
    smallOf A lim.nl child.right ch.2 (by decide)⟩

theorem send31 (A : Base Γ) (lim : Bounded Γ L X i h k u)
    (line : LineData Γ X w w' i h k u)
    (tag : Strong.Pf Γ (numeralF k 31) 0)
    (header : Parts Γ c y h) (outer : Parts Γ v b u)
    (child : Parts Γ e r b) (payload : Parts Γ d x e)
    (miss : Fits Γ (stage.view (slots L Z X l D M i h k u c d v x y v r)
      MatrixEval.RejectPath.Unary.missing) (2^238)) :
    Strong.Pf Γ (bad MatrixEval.RejectPath.Unary.bad L Z X l D M i h k u) (2^239) :=
  send (limits31 A lim line header outer child payload)
    (select31 A line.head line.label line.payload tag header outer child payload) miss

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.One
end
