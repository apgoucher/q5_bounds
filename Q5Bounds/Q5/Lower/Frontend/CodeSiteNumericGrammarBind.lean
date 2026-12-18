import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericParseComparison
import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericAssignTwo
import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericQuantMeaning

/-! # Bounded existential and universal rows in the grammar

The emission table names the term at displacement two. Its numerical
answer and its emission certificate enter the binder rule together.
The formula child, in contrast, receives a real head and displacement zero.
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

open Row.MP (numMap)
open Row.MP.Tag (mapLit)
variable {N' b c p σ o a : Fin n}

theorem GrammarSite.quantified (site : GrammarSite Γ G s Λ A H S)
    (fees : ∀ m, RawSeparate.sepF (Arithmetic.clause m) ∈ Λ)
    (every : Bool) (code : BindCode Γ every x y c)
    (live : Pf Γ (.mem σ (s 2)) 0)
    (nN : Pf Γ (number N) 0) (nz : Pf Γ (number z) 0) (nx : Pf Γ (number x) 0)
    (ny : Pf Γ (number y) 0) (nc : Pf Γ (number c) 0)
    (na : Pf Γ (number a) 0) (no : Pf Γ (number o) 0) (nN' : Pf Γ (number N') 0)
    (nt : Pf Γ (number t) 0) (zero : Pf Γ (numeralF z 0) 0)
    (two : Pf Γ (numeralF t 2) 0) (one : Pf Γ (numeralF i 1) 0)
    (sum : Pf Γ (plus N i N') 0)
    (asn : Pf Γ (Assigned (combined Rest.rest) (s 4) σ N z a) 0)
    (term : Pf Γ (entryF 0 S N t x) 0)
    (source : Pf Γ (entryF 1 S N' z y) 0)
    (row : Pf Γ (entryF 1 H z c p) 0) :
    Pf Γ (signed (combined Rest.rest) (s 2) (s 3) c p σ a o) (2^238+2^237) := by
  have sg := combinedSize (Rest.small.trans (by decide))
  refine pad (site.withBoundTerm (d:=2^238+2^236) nN nz nt nx na zero two term live asn
    ((signedSize sg ..).trans (by decide)) ?_) (by decide)
  intro m Δ f e r h u _ _ pr₁ pr₂ _ nu hit emit
  rw [signedMap]
  have sm := carry e sum
  have av := carry e asn
  have child := carry e source
  have main := carry e row
  rw [Line.rename_plus] at sm
  rw [assignedMap] at av
  rw [entryMap] at child main
  exact binderAnswer (site.map e) fees every (code.map e) (carry e live)
    (numMap e nN) (numMap e nz) (numMap e nx) (numMap e ny) (numMap e nc)
    (numMap e na) (numMap e no) (numMap e nN') (mapLit e zero)
    (mapLit e two) (mapLit e one) sm av child main pr₁ pr₂ nu hit emit

theorem GrammarSite.binderRow (site : GrammarSite Γ G s Λ A H S)
    (fees : ∀ m, RawSeparate.sepF (Arithmetic.clause m) ∈ Λ)
    (η : Nat → Fin n) (every : Bool) (ex : Index.Eval Γ η (.var 17) x)
    (ey : Index.Eval Γ η (.var 18) y) (et : Index.Eval Γ η (.lit 2) t)
    (eu : Index.Eval Γ η (.lit 0) w)
    (en : Index.Eval Γ η (MatrixEval.Table.plus (.var 15) (.lit 1)) N')
    (term : Pf Γ (entryF 0 S (η 15) t x) 0)
    (body : Pf Γ (entryF 1 S N' w y) 0) :
    (TreeRule.hit 1 (.var 15) (.lit 0) (boundTree every (.var 17) (.var 18))).Valid Γ S η := by
  intro N z c en₀ ez ec
  cases en₀ with | var _ nn =>
  cases ex with | var _ xn =>
  cases ey with | var _ yn =>
  cases et with | lit _ tn two =>
  cases en with | add l r nn' sum =>
  cases l
  cases r with | lit _ _ one =>
  have rew := site.rezero η eu ez body
  let R := entryF 1 S N' z (η 18)
  let i := Force.addContext Γ R
  have t := site.map i
  have sg := combinedSize (Rest.small.trans (by decide))
  suffices v : Pf (R::Γ) (entryF 1 S (η 15) z c) (Work+30000) from
    pad (v.inlineProof rew) (by decide)
  refine writeFormula sg t.book.basis t.dom t.law (DecoderArithmetic.Values.num i nn)
    (ez.map i).numeric (ec.map i).numeric ?_
  intro m Δ f j p σ a o live row nN nz zero nc _ na no asn
  let e := Force.comp i j
  refine pad (withBindCode (site.book.map e).basis every (ec.map e)
    (d:=2^238+2^237) ?_) (by decide)
  intro Θ q x y ax ay code
  cases ax; cases ay
  let g := Force.comp e q
  have parent := carry q row
  have child := carry (Force.comp j q) (get (Γ:=R::Γ) (p:=R) (d:=0) List.mem_cons_self)
  have trm := carry g term
  unfold R at child
  rw [entryMap] at parent child trm
  have sa := carry q asn
  have ss := carry g (raise0 sum)
  rw [assignedMap] at sa
  rw [Line.rename_plus] at ss
  have live' := carry q live
  have nN' := numMap q nN
  have nz' := numMap q nz
  have nc' := numMap q nc
  have na' := numMap q na
  have no' := numMap q no
  have zero' := mapLit q zero
  have h := (site.map g).quantified fees every code live'
    nN' nz' (numMap g (raise0 xn)) (numMap g (raise0 yn))
    nc' na' no' (numMap g (raise0 nn'))
    (numMap g (raise0 tn)) zero' (mapLit g (raise0 two)) (mapLit g (raise0 one))
    ss sa trm child parent
  exact h

theorem GrammarSite.binderCase (site : GrammarSite Γ G s Λ A H S)
    (fees : ∀ m, RawSeparate.sepF (Arithmetic.clause m) ∈ Λ) (η : Nat → Fin n) :
    (TreeRule.seen 0 (.var 15) (.lit 2) (.var 17)
      (.seen 1 (MatrixEval.Table.plus (.var 15) (.lit 1)) (.lit 0) (.var 18)
        (.both (.hit 1 (.var 15) (.lit 0) (exCode (.var 17) (.var 18)))
          (.hit 1 (.var 15) (.lit 0) (allCode (.var 17) (.var 18)))))).Valid Γ S η := by
  intro N t x en et ex term N' w y e' ew ey body
  cases en
  exact ⟨site.binderRow fees η false ex ey et ew e' term body,
    site.binderRow fees η true ex ey et ew e' term body⟩

end Truth
end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan
end
