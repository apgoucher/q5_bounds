import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericGrammarLess
import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericGrammarBind
import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericGrammarArithmetic
import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericGrammarEqual
import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericTrackSucc
import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericConnectives
import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericAssemble

/-! # Closure of the numerical grammar

Use the same arithmetic assignment for all the rules. In particular the
two filter sets are the very sets provided by the construction in Scan.
-/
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

theorem GrammarSite.successorCase (site : GrammarSite Γ G s Λ A H S) (η : Nat → Fin n) :
    (TreeRule.seen 0 (.var 15) (.var 16) (.var 17)
      (.hit 0 (.var 15) (.var 16) (succ (.var 17)))).Valid Γ S η := by
  intro N w x en ew ex row M w' y em ew' ey
  cases en; cases ew; cases em with | var _ nn =>
  cases ew' with | var _ nw =>
  cases ex with | var _ nx =>
  have sg := combinedSize (Rest.small.trans (by decide))
  refine pad (writeTerm sg site.book.basis site.dom site.law nn nw ey.numeric ?_) (by decide)
  intro m Δ f j σ a live nN nw ny na assigned
  have q := site.map j
  have g := carry j row
  rw [entryMap] at g
  have t := childTerm sg q.book.ground q.law nN nw
    (raise0 (DecoderArithmetic.Values.num j nx)) na g live assigned
  cases ey.map j with | pair c₂ inner _ outer =>
  cases c₂ with | lit _ _ two =>
  cases inner with | pair c₁ args _ second =>
  cases c₁ with | lit _ _ one =>
  cases args with | pair source c₀ _ first =>
  cases source
  cases c₀ with | lit _ _ zero =>
  exact succOutput q.book q.reg q.add q.paid q.fixed
    ⟨raise0 zero,raise0 one,raise0 two,raise0 first,raise0 second,raise0 outer⟩ ny t

theorem grammar (reg : Registered Λ) (add : adjoinF ∈ Λ) (paid : Row.Rejection.Term.law ∈ Λ)
    (fees : ∀ m, RawSeparate.sepF (Arithmetic.clause m) ∈ Λ) : Scan.Closed Λ G := by
  intro n Γ s A H S book dom fixed law m Δ f j η _
  have a : GrammarSite Γ G s Λ A H S := ⟨book,reg,add,paid,dom,fixed,law⟩
  have b := a.map j
  exact ⟨b.variableCase η, b.zeroCase η, b.successorCase η, b.arithmeticCase fees η,
    b.constantCase η false, b.constantCase η true, b.equalityCase η, b.lessCase fees η,
    b.negationCase η, b.binaryCase η, b.binderCase fees η⟩

end Truth
end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan
end
