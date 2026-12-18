import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericCases
import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericDouble

/-! # The two arithmetic cases of the numerical grammar -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan
open Q5Bounds.Q5.Lower
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open LaverWA0 VonNeumannArithmetic CodeInduction
open GraphKit (depth)
open Source.Forcing.Arithmetic.Test (numeralF tagged)
open Source.Forcing.Decoder (four)
open Strong (Pf pad carry get)
open Row.Rejection.Trail (Fits done)
open Row.Rejection.Probe.Logic.Special.Alignment (index)
open SetArithmetic (rename)
open Search.Reflection.Operation.Forward.Joint (adjoinF)
open Source.Forcing.Arithmetic.Test (pairF)
open private Line.rename_num Line.rename_plus Line.rename_number Line.rename_pair
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open Row.MP (sat)
open HistoryAgreement.Graph (Ground)
variable {n d j : Nat} {Γ : List (HF.Formula n)} {s : Fin 6 → Fin n}
    {Λ : List (HF.Formula 0)} {G good : HF.Formula 1} {R : HF.Formula 5}
    {U H T D : Fin n} {ρ : Fin 4 → Fin n}

namespace Truth
variable {N w x z y A S v t i : Fin n}
attribute [local irreducible] combined Rest.rest

open MatrixEval (E succ equal ltCode exCode allCode)
open Index.Grammar (TreeRule)

theorem GrammarSite.operation (site : GrammarSite Γ G s Λ A H S)
    (fees : ∀ m, RawSeparate.sepF (Arithmetic.clause m) ∈ Λ)
    (η : Nat → Fin n) (mul : Bool)
    (nx : AddSeed.Pf Γ (number (η 17)) 0) (ny : AddSeed.Pf Γ (number (η 18)) 0)
    (left : Pf Γ (entryF 0 S (η 15) (η 16) (η 17)) 0)
    (right : Pf Γ (entryF 0 S (η 15) (η 16) (η 18)) 0) :
    (TreeRule.hit 0 (.var 15) (.var 16)
      (MatrixEval.binary (Index.Emit.doubleTag mul) (.var 17) (.var 18))).Valid Γ S η := by
  intro N w a en ew ea
  cases en with | var _ nn =>
  cases ew with | var _ nw =>
  have sg := combinedSize (Rest.small.trans (by decide))
  refine pad (writeTerm sg site.book.basis site.dom site.law nn nw ea.numeric ?_) (by decide)
  intro m Δ f j σ r live nN nw na nr assigned
  have q := site.map j
  have l := carry j left
  have u := carry j right
  rw [entryMap] at l u
  have tx := childTerm sg q.book.ground q.law nN nw
    (raise0 (DecoderArithmetic.Values.num j nx)) nr l live assigned
  have ty := childTerm sg q.book.ground q.law nN nw
    (raise0 (DecoderArithmetic.Values.num j ny)) nr u live assigned
  cases ea.map j with | pair t r₃ _ outer =>
  cases t with | lit _ _ two =>
  cases r₃ with | pair o r₂ _ third =>
  cases o with | lit _ _ op =>
  cases r₂ with | pair a₁ r₁ _ second =>
  cases a₁
  cases r₁ with | pair a₂ z _ first =>
  cases a₂
  cases z with | lit _ _ zero =>
  exact doubleOutput (mul:=mul) q.book q.reg q.add q.paid fees q.fixed
    ⟨raise0 zero,raise0 op,raise0 two,raise0 first,raise0 second,raise0 third,raise0 outer⟩ na tx ty

theorem GrammarSite.arithmeticCase (site : GrammarSite Γ G s Λ A H S)
    (fees : ∀ m, RawSeparate.sepF (Arithmetic.clause m) ∈ Λ)
    (η : Nat → Fin n) :
    (TreeRule.seen 0 (.var 15) (.var 16) (.var 17)
      (.seen 0 (.var 15) (.var 16) (.var 18)
        (.both (.hit 0 (.var 15) (.var 16) (MatrixEval.binary 2 (.var 17) (.var 18)))
          (.hit 0 (.var 15) (.var 16) (MatrixEval.binary 3 (.var 17) (.var 18)))))).Valid Γ S η := by
  intro N w x en ew ex hx M v y em ev ey hy
  cases en; cases em; cases ew; cases ev
  cases ex with | var _ xn =>
  cases ey with | var _ yn =>
  exact ⟨site.operation fees η false xn yn hx hy,site.operation fees η true xn yn hx hy⟩

end Truth
end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan
end
