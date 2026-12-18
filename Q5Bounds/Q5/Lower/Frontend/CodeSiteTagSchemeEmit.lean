import Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemeEmitRow
import Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemePattern

/-! # Assembling the two fixed axiom clauses from their semantic deductions -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Tag.Scheme
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open CodeInduction Row Row.Rejection
open Source.Forcing.Arithmetic.Test (numeralF)
open Item1SchemaChallenge (sig)
open Trail (Fits Stage)
open Probe.Calc (Tree)
open Row.Rejection.Flag (Register)
open DecoderArithmetic.Values (num)
variable {n m : Nat} {Γ : List (HF.Formula n)}
    {x y t z i h w p q a b L r R l M c v : Fin n} {k : Bool}
    {C : SortContext sig} {st : Stage C m} {ρ : Fin m → Fin n}
    {G : HF.Formula 1} {Λ : List (HF.Formula 0)} {S : Fin 6 → Fin n}

namespace Emit
private theorem atStage (sem : Semantic G Λ k)
    (run : Placed Γ G Λ S st ρ L r R l M c v)
    (pos : Register st ρ 15 x) (rx : Register st ρ 16 p) (ry : Register st ρ 17 q)
    (nx : AddSeed.Pf Γ (number x) 0)
    (np : AddSeed.Pf Γ (number p) 0) (nq : AddSeed.Pf Γ (number q) 0) :
    Fits Γ (st.view ρ (test k)) (2^241) := by
  refine (labelAt (j:=0) (goal:=test k) (d:=2^240+160200)
    run.book.basis (by decide) ?_).pad (by decide)
  intro m₁ Δ₁ g₁ e₁ y ny zero
  refine labelAt (j:=1) (goal:=test k) (d:=2^240+110200)
    (run.book.basis.map e₁) (by decide) ?_
  intro m₂ Δ₂ g₂ e₂ a na one
  let r := Force.comp e₁ e₂
  refine withStamp (d:=2^240) (goal:=test k) (run.book.basis.map r) k
    (AddSeed.pad (num r nx) (by decide)) (AddSeed.pad (num e₂ ny) (by decide)) ?_
  intro m₃ Δ₃ g₃ e₃ i h w t z s
  let u := Force.comp r e₃
  refine (wrapAt (d:=2^239+2^230) (goal:=test k) (run.book.basis.map u) k
    (rx.map (g₃ ∘ g₂ ∘ g₁)) (ry.map (g₃ ∘ g₂ ∘ g₁)) (num u np) (num u nq) ?_).pad (by decide)
  intro m₄ Δ₄ g₄ e₄ b nb rd tree
  let v := Force.comp u e₄
  let j := Force.comp e₃ e₄
  let l := Force.comp e₂ j
  have keepY := num l ny
  have litY := labelMap l zero
  exact emit sem (run.map v) (pos.map (g₄ ∘ g₃ ∘ g₂ ∘ g₁)) (rx.map (g₄ ∘ g₃ ∘ g₂ ∘ g₁)) (ry.map (g₄ ∘ g₃ ∘ g₂ ∘ g₁))
    (num v nx) (num v np) (num v nq) (s.map e₄)
    keepY litY (num j na) (labelMap j one) nb rd tree

theorem clause (sem : Semantic G Λ k) : Clause G Λ (test k) := by
  intro n Γ S L r R l M c v a ρ lim m Δ g i z x y nz nx ny
  have b := ((a.place lim).map i).push z 15 (by decide)
  have t := (b.push x 16 (by decide)).push y 17 (by decide)
  exact atStage sem t ⟨.there (.there .here),rfl,rfl⟩ ⟨.there .here,rfl,rfl⟩
    ⟨.here,rfl,rfl⟩ nz.num.arithmetic nx.num.arithmetic ny.num.arithmetic

end Emit

theorem Semantic.sep (h : Semantic G Λ false) : Clause G Λ sepTest := Emit.clause h

theorem Semantic.collect (h : Semantic G Λ true) : Clause G Λ collTest := Emit.clause h

end Q5Bounds.Frontend.SetProof.Prepared.Tag.Scheme
end
