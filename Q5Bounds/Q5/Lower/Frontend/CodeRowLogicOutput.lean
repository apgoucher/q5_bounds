import Q5Bounds.Q5.Lower.Frontend.CodeRowTableBase

/-! # Retaining the logical query registers through the table allocation

The scanner adds the radius, length, encoded product and modulus in
that order. The original search limit stays in force at each push.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Counter
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open MP.Witness.Reach (Base)
open AddSeed (Pf pad)
variable {n : Nat} {Γ : List (HF.Formula n)}

theorem queryOutput {f : Fin 17 → Fin n} {L Z l₀ D M₀ h t o a b p q u w r l c M v : Fin n}
    (A : Base Γ) (bounds : Bounded Γ L (f 12) (f 11) (f 6) (f 5) (f 4))
    (nr : Pf Γ (number r) 512) (nl : Pf Γ (number l) 0)
    (nm : Pf Γ (number M) 0) (nc : Pf Γ (number c) 0)
    (succ : Pf Γ (successor v c) 0) (len : Length Γ r l)
    (small : Trail.Small Γ L c (2^230)) :
    let σ := slots (querySlots f L Z l₀ D M₀ h t o a b p q u w) r l c M
    Output Γ stage σ L r l M c v ∧ Calc.Tree Γ stage.slots σ stage.reg (.var 14) r 3 := by
  have k := Logic.limit f L Z l₀ D M₀ h
  have e := (((((((k.push t 12).push o 22).push a 13).push b 21).push p 23).push q 24).push u 25).push w 26
  have lim := (((e.push r 14).push l 2).push c 3).push M 4
  exact ⟨⟨A,lim,⟨.there (.there .here),rfl,rfl⟩,⟨.there .here,rfl,rfl⟩,⟨.here,rfl,rfl⟩,
    pad nl (by decide),pad nm (by decide),pad nc (by decide),pad bounds.nl (by decide),
    small,succ,len⟩,.reg ⟨.there (.there (.there .here)),rfl,rfl⟩ nr⟩

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Counter
end
