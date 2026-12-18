import Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryCounterPacket
import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicMissingSpan

/-! # The three opening bounds of a unary comparison table

In addition to the requested comparison at index 0+x+y, the scanner
bounds the substitution and arity fields by the very same radius.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.One.Counter
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Logic.Special.Counter (Span)
open MP.Witness.Reach (Base)
open Trail (Stage Fits)
open AddSeed (Pf pad)
open Calc (Tree)
open DecoderArithmetic.Values (num carry)

variable {n m : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {g : Fin n → Fin m} {R z i a x y v d : Fin n}

structure Wide (Γ : List (HF.Formula n)) (R z i a x y v d : Fin n) : Prop where
  span : Span Γ R z i a x y
  nv : Pf Γ (number v) 512
  nd : Pf Γ (number d) 512
  term : Pf Γ (.mem v R) 48
  count : Pf Γ (.mem d R) 48

theorem Wide.map (w : Wide Γ R z i a x y v d) (e : Force.extend g Γ Δ) :
    Wide Δ (g R) (g z) (g i) (g a) (g x) (g y) (g v) (g d) :=
  ⟨w.span.map e, num e w.nv, num e w.nd, carry e w.term, carry e w.count⟩

theorem Wide.tests (w : Wide Γ R z i a x y v d) (A : Base Γ)
    {L Z X l₀ D M₀ j h k u c t r l C M : Fin n} :
    let σ := table (One.slots L Z X l₀ D M₀ j h k u c d v x y t r) R l C M
    Fits Γ (check.view σ covers) bound ∧
    Fits Γ (check.view σ (.lt (.var 12) (.var 14))) bound ∧
    Fits Γ (check.view σ (.lt (.var 10) (.var 14))) bound := by
  let σ := table (One.slots L Z X l₀ D M₀ j h k u c d v x y t r) R l C M
  let T := Tree Γ check.slots σ check.reg
  have v₀ : T (.lit 0) z 0 := .lit w.span.nz (by decide) w.span.zero
  have vx : T (.var 13) x 0 := .reg ⟨(.there (.there (.there (.there (.there (.there (.there .here))))))),rfl,rfl⟩ w.span.nx
  have vy : T (.var 21) y 1 := .reg ⟨(.there (.there (.there (.there (.there (.there .here)))))),rfl,rfl⟩ w.span.ny
  have vv : T (.var 12) v 0 := .reg ⟨(.there (.there (.there (.there (.there (.there (.there (.there .here)))))))),rfl,rfl⟩ w.nv
  have vd : T (.var 10) d 0 := .reg ⟨(.there (.there (.there (.there (.there (.there (.there (.there (.there .here))))))))),rfl,rfl⟩ w.nd
  have vr : T (.var 14) R 0 := .reg ⟨(.there (.there (.there .here))),rfl,rfl⟩ w.span.nr
  have sum := Tree.add w.span.na w.span.last (Tree.add w.span.ni w.span.first v₀ vx) vy
  exact ⟨(Tree.checkLess (t:=check) A sum vr w.span.hit (by decide) (by decide)).pad (by decide),
    (Tree.checkLess (t:=check) A vv vr w.term (by decide) (by decide)).pad (by decide),
    (Tree.checkLess (t:=check) A vd vr w.count (by decide) (by decide)).pad (by decide)⟩

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.One.Counter
end
