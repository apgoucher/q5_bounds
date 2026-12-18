import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicSpecialQuotient
import Q5Bounds.Q5.Lower.Frontend.CodeRowFlagReadValue
import Q5Bounds.Q5.Lower.Frontend.CodeRowBinderAlignVariable
import Q5Bounds.Q5.Lower.Frontend.CodeRowReportNegative

/-! # Stable readings of the leaves of a substitution row -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Counter
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open CodeInduction DecoderArithmetic
open Source.Forcing.Arithmetic (prodF)
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open Strong (Pf pad get extra carry fit ap)
open SetArithmetic (Slots rename three)
open GraphKit (depth depth_ex depth_rename depth_and)
open MatrixEval (Arg E P)
open MatrixEval.Limited (wks top graph)
open Item1SchemaChallenge (sig)
open Item1IntrinsicQuantified (N)
open MP.Witness.Reach (Base)
open MP.Witness.Reach.Pure (Mod Div)
open Calc (test openRegister openLiteral)
open Flag.Read (Reg)
open Unread (Output)
open private Line.rename_prod Line.rename_ex Line.rename_and Line.rename_num Line.rename_pair
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {B : SortContext sig} {n m d e j k : Nat} {Γ : List (HF.Formula n)}
  {s : Slots B [] m} {ρ : Nat → Arg B} {f : Fin m → Fin n}
  {x y z a r i h w v U T D M q l L c b u t : Fin n} {p : HF.Formula n}
  {α β γ : E} {insert form : Bool}

open private Unary.Alignment.oneSame from Q5Bounds.Q5.Lower.Frontend.CodeRowBinderAlignVariable

/-- A compiled expression has a prescribed output in all extensions that
retain the same values for its source registers. -/
def Known (Γ : List (HF.Formula n)) (s : Slots B [] m) (f : Fin m → Fin n)
    (ρ : Nat → Arg B) (e : E) (x : Fin n) (d : Nat) : Prop :=
  ∀ {n' : Nat} {Δ : List (HF.Formula n')} {g : Fin n → Fin n'},
    Force.extend g Γ Δ → Base Δ →
    ∀ {C : SortContext sig} {m'} (u : Slots C [] m') (v : Fin m' → Fin n') (τ : Nat → Arg C)
      (z : Fin n'), (∀ {i y}, Reg s f ρ i y → Reg u v τ i (g y)) →
      Pf Δ (Output u v τ e z) 0 → depth (Output u v τ e z) ≤ 2^245 →
      Pf Δ (.eq z (g x)) d

theorem Known.reg (r : Reg s f ρ j x) : Known Γ s f ρ (.var j) x (2^226) := by
  intro n' Δ g e A C m' u v τ z keep H _
  obtain ⟨i,hi,w⟩ := keep r
  exact pad (openRegister A j i hi w H) (by decide)

theorem Known.lit (r : Pf Γ (numeralF x j) 24) (small : j ≤ 1) :
    Known Γ s f ρ (.lit j) x (2^226) := by
  intro n' Δ g e A C m' u v τ z _ H _
  let P := numeralF z j
  let Q := numeralF (g x) j
  let a := Force.comp (Force.addContext Δ P) (Force.addContext (P::Δ) Q)
  have lhs := openLiteral (s:=u) (f:=v) (ρ:=τ) (x:=z) A j (by omega) H
  have rhs := carry e r
  rw [Line.rename_num] at rhs
  have mid : AddSeed.Pf (Q::P::Δ) (.eq z (g x)) 1800 := by
    have p : AddSeed.Pf (Q::P::Δ) (numeralF z j) 24 := AddSeed.get (.tail _ List.mem_cons_self)
    have q : AddSeed.Pf (Q::P::Δ) (numeralF (g x) j) 24 := AddSeed.get List.mem_cons_self
    have h : j = 0 ∨ j = 1 := by omega
    rcases h with hj|hj
    · rw [hj] at p q
      exact AddSeed.pad (MP.Witness.Reach.Pure.zeroUnique (A.map a)
        (AddSeed.pad p (by decide)) (AddSeed.pad q (by decide))) (by decide)
    · rw [hj] at p q
      exact Unary.Alignment.oneSame (A.map a).facts.data.basis.env p q
  have v := mid.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl
  exact pad ((v.inlineProof (extra P rhs)).inlineProof lhs) (by decide)

theorem Known.pad (r : Known Γ s f ρ α x d) (de : d ≤ e) : Known Γ s f ρ α x e := by
  intro n' Δ g h A C m' u v τ z keep H sz
  exact Strong.pad (r h A u v τ z keep H sz) de

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Counter
end
