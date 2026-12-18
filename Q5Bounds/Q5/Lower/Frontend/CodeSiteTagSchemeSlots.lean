import Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemeAtomScanBounds
import Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemeSlotsBranch

/-! # Sharing the interval endpoints between successive slot tests -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Tag.Scheme
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction Row Row.Rejection
open YesMetaZFC.Logic FirstOrder
open Item1SchemaChallenge (sig)
open MatrixEval.RejectPath
open Trail (Fits Stage)
open Probe.Calc (Tree)
variable {n m : Nat} {Γ : List (HF.Formula n)} {G : HF.Formula 1}
  {Λ : List (HF.Formula 0)} {S : Fin 6 → Fin n}
  {C : SortContext sig} {st : Stage C m} {ρ : Fin m → Fin n}
  {L r R l M c v y x₁ x₂ y₁ y₂ : Fin n} {goal : MatrixEval.P}

theorem openSlots (run : Placed Γ G Λ S st ρ L r R l M c v)
    (dep : Tree Γ st.slots ρ st.reg (.var 16) y 3) (ny : AddSeed.Pf Γ (number y) 0)
    (a₁ : Tree Γ st.slots ρ st.reg (.var 17) x₁ 3)
    (b₁ : Tree Γ st.slots ρ st.reg (.var 18) y₁ 3)
    (a₂ : Tree Γ st.slots ρ st.reg (.var 19) x₂ 3)
    (b₂ : Tree Γ st.slots ρ st.reg (.var 20) y₂ 3) (k : Bool)
    (go : ∀ {o} {Θ : List (HF.Formula o)} {g : Fin n → Fin o}, Force.extend g Γ Θ →
      ∀ d₁ d₂ d₃, Strong.Pf Θ (successor (g y) d₁) 0 →
      Strong.Pf Θ (successor d₁ d₂) 0 → Strong.Pf Θ (successor d₂ d₃) 0 →
      Slot Θ k d₁ d₂ d₃ (g x₁) (g y₁) → Slot Θ k d₁ d₂ d₃ (g x₂) (g y₂) →
      Fits Θ (st.view (g ∘ ρ) goal) (2^239)) :
    Fits Γ (st.view ρ (.imp (TheoryCode.slots (.var 15) (.lit (if k then 1 else 0)) (.var 16)
      (.var 17) (.var 18)) (.imp (TheoryCode.slots (.var 15) (.lit (if k then 1 else 0))
        (.var 16) (.var 19) (.var 20)) goal))) (2^241) := by
  refine (Offset.withThree (d:=2^239+2^235+2^235) run.book.basis dep ny k ?_).pad (by decide)
  intro o Θ g i d₁ d₂ d₃ s₁ s₂ s₃ left right
  have A := run.book.basis.map i
  refine Offset.readSlot (d₁:=d₁) (d₂:=d₂) (d₃:=d₃) (k:=k)
    (d:=2^239+2^235) A (a₁.map i) (b₁.map i) left right ?_
  intro Δ j first
  refine Offset.readSlot (d₁:=d₁) (d₂:=d₂) (d₃:=d₃) (k:=k)
    (d:=2^239) (A.map j) ((a₂.map i).map j) ((b₂.map i).map j) (left.map j) (right.map j) ?_
  intro Ξ u second
  let e := Force.comp j u
  have eg := Force.comp i e
  exact go (g:=g) eg d₁ d₂ d₃ (Strong.carry e s₁) (Strong.carry e s₂)
    (Strong.carry e s₃) (first.map u) second

end Q5Bounds.Frontend.SetProof.Prepared.Tag.Scheme
end
