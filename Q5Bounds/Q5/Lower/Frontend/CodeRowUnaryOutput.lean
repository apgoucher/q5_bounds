import Q5Bounds.Q5.Lower.Frontend.CodeRowTableBase

/-! # Table registers at the entry to the unary closure scan -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.One.Counter
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic

variable {n : Nat} {Γ : List (HF.Formula n)} {f : Fin 17 → Fin n}
  {head : Bool} {c d v x y N R l C M w : Fin n}

theorem Record.output (u : Record Γ head f c d v x y N R l C M w)
    {L Z l₀ D M₀ a r : Fin n}
    (bounds : Bounded Γ L (f 12) (f 11) (f 6) (f 5) (f 4))
    (small : Trail.Small Γ L C (2^230)) :
    let σ := table (One.slots L Z (f 12) l₀ D M₀ (f 11) (f 6) (f 5) (f 4) c d v x y a r) R l C M
    Logic.Special.Counter.Output Γ check σ L R l M C w ∧
    Calc.Tree Γ check.slots σ check.reg (.var 14) R 3 := by
  let σ := table (One.slots L Z (f 12) l₀ D M₀ (f 11) (f 6) (f 5) (f 4) c d v x y a r) R l C M
  have lim : check.Limit σ L := by
    have h := ((((Trail.onPath L Z (f 12) l₀ D M₀).push (f 11) 5).push
      (f 6) 6).push (f 5) 7).push (f 4) 8
    have k := ((((((h.push c 9).push d 10).push v 12).push x 13).push y 21).push a 22).push r 23
    exact (((k.push R 14).push l 2).push C 3).push M 4
  obtain ⟨_,_,wide⟩ := u.range
  exact ⟨⟨lookupBase.map u.scope,lim,⟨.there (.there .here),rfl,rfl⟩,
      ⟨.there .here,rfl,rfl⟩,⟨.here,rfl,rfl⟩,
      AddSeed.pad u.size (by decide),AddSeed.pad u.factor (by decide),
      AddSeed.pad u.value (by decide),AddSeed.pad bounds.nl (by decide),
      small,u.succ,u.length⟩,
    .reg ⟨.there (.there (.there .here)),rfl,rfl⟩ wide.span.nr⟩

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.One.Counter
end
