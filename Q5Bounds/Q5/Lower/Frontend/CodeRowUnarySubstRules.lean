import Q5Bounds.Q5.Lower.Frontend.CodeRowUnarySubstDeny
import Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryNoReplace

/-! # Free substitution at the scan boundary

Only the tag 31 variable clause applies. The two tag 29 clauses and
the tag 30 clause have false antecedents, independently of the table.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.One.Counter.Sub
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic

variable {n : Nat} {Γ : List (HF.Formula n)} {f : Fin 17 → Fin n}
  {formula : Bool} {c d v x y z R l C M w : Fin n}

theorem Record.output (u : Record Γ formula f c d v x y z R l C M w)
    {L Z l₀ D M₀ r : Fin n}
    (bounds : Bounded Γ L (f 12) (f 11) (f 6) (f 5) (f 4))
    (small : Trail.Small Γ L C (2^230)) :
    let σ := table (One.slots L Z (f 12) l₀ D M₀ (f 11) (f 6) (f 5) (f 4) c d v x y v r) R l C M
    Logic.Special.Counter.Output Γ check σ L R l M C w ∧
    Calc.Tree Γ check.slots σ check.reg (.var 14) R 3 := by
  let σ := table (One.slots L Z (f 12) l₀ D M₀ (f 11) (f 6) (f 5) (f 4) c d v x y v r) R l C M
  have lim : check.Limit σ L := by
    have h := ((((Trail.onPath L Z (f 12) l₀ D M₀).push (f 11) 5).push
      (f 6) 6).push (f 5) 7).push (f 4) 8
    have k := ((((((h.push c 9).push d 10).push v 12).push x 13).push y 21).push v 22).push r 23
    exact (((k.push R 14).push l 2).push C 3).push M 4
  obtain ⟨_,_,wide⟩ := u.range
  exact ⟨⟨lookupBase.map u.scope,lim,⟨.there (.there .here),rfl,rfl⟩,
      ⟨.there .here,rfl,rfl⟩,⟨.here,rfl,rfl⟩,
      AddSeed.pad u.size (by decide),AddSeed.pad u.factor (by decide),
      AddSeed.pad u.value (by decide),AddSeed.pad bounds.nl (by decide),
      small,u.succ,u.length⟩,
    .reg ⟨.there (.there (.there .here)),rfl,rfl⟩ wide.span.nr⟩

open Logic.Special.Counter (remainingPrice)
open Trail (Stage Small Fits)
open MatrixEval (P)
open Trail.Stage (Test)

def Need (test : ∀ {n : Nat}, List (HF.Formula n) → Fin n → (Fin 21 → Fin n) → Prop) : Prop :=
  ∀ {n : Nat} {Γ : List (HF.Formula n)} {f : Fin 17 → Fin n} {formula : Bool}
    {c d v x y z R l C M w : Fin n},
    Record Γ formula f c d v x y z R l C M w →
    ∀ L Z l₀ D M₀ r,
    Bounded Γ L (f 12) (f 11) (f 6) (f 5) (f 4) →
    Small Γ L R (2^230) → Small Γ L l (2^230) → Small Γ L C (2^230) → Small Γ L M (2^230) →
    let σ := table (One.slots L Z (f 12) l₀ D M₀ (f 11) (f 6) (f 5) (f 4) c d v x y v r) R l C M
    test Γ L σ

theorem inactive {j : Nat} {e : MatrixEval.E} {p : P} (hj : j < 31) :
    Need fun Γ L σ => Test Γ check σ L (Stage.Clause.atTag j e p) remainingPrice := by
  intro n Γ f formula c d v i₀ j₀ z R l C M w u L Z l₀ D M₀ r _ _ _ _ _
    σ m Δ g h t a b x y k _ _ _ _ _ _
  have reg : Row.Rejection.Flag.Register check.six (Stage.args6 (g ∘ σ) t a b x y k) 7 (g (f 5)) :=
    sixTag (f:=f) (L:=L) (Z:=Z) (l₀:=l₀) (D:=D) (M₀:=M₀) (c:=c) (d:=d) (v:=v)
      (i₀:=i₀) (j₀:=j₀) (a₀:=v) (r:=r) (R:=R) (l:=l) (C:=C) (M:=M) g t a b x y k
  exact wrongGuard (lookupBase.map (u.map h).scope) reg
    (i:=31) (j:=j) le_rfl (by omega) (by omega) (u.map h).label _

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.One.Counter.Sub
end
