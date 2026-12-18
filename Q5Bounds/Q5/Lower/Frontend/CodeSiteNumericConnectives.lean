import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericCases
import Q5Bounds.Q5.Lower.Frontend.CodeRowTableRangeBase
import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericGateBinary

/-! # The bounded choice of a connective in the grammar

The operation number comes from inside the theory. Use the two
bounds of the grammar to dispatch it to the four possible gates.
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

open MatrixEval.Coding (pair)
open Index.Grammar (TreeRule)
open Strong (K ap extra)
open Row.Rejection.Probe.Logic.Special.Counter
variable {l r a u : Fin n}
private theorem gateOf (j : Nat) (h : 4 < j) (e : j < 9) : ∃ g : GateKind, g.tag = j := by
  have : j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 := by omega
  rcases this with rfl|rfl|rfl|rfl
  · exact ⟨.both,rfl⟩
  · exact ⟨.either,rfl⟩
  · exact ⟨.arrow,rfl⟩
  exact ⟨.iff,rfl⟩

private theorem gateCases (B : Row.MP.Witness.Reach.Base Γ)
    (four : AddSeed.Pf Γ (numeralF l 4) 0) (nine : AddSeed.Pf Γ (numeralF r 9) 0)
    (lt : Pf Γ (.mem l t) 0) (gt : Pf Γ (.mem t r) 0)
    (next : ∀ g : GateKind, Pf (numeralF t g.tag :: Γ) (entryF 1 S N z a) (Work+2^232)) :
    Pf Γ (entryF 1 S N z a) (2^239) := by
  let P := (entryF 1 S N z a).imp .bot
  let e := Force.addContext Γ P
  have no (j : Nat) (hj : j < 9) : Pf (P::Γ) ((numeralF t j).imp .bot) (Work+2^232+1000) := by
    by_cases h : j ≤ 4
    · exact pad (extra P (Range.below B h (by decide) four.arithmetic
        (pad lt (by decide)))) (by decide)
    obtain ⟨g,rfl⟩ := gateOf j (by omega) hj
    have k : Pf (numeralF t g.tag :: P :: Γ) (entryF 1 S N z a) (Work+2^232) :=
      (next g).weaken (by
        intro q h
        rcases List.mem_cons.mp h with rfl|h
        · exact List.mem_cons_self
        exact .tail _ (.tail _ h))
    have fail := ap (get (p:=P) (d:=0) (.tail _ List.mem_cons_self)) k
    apply fail.impI.enlarge _ (by decide)
    have sp := Row.Rejection.Probe.literalSizeAll t g.tag
    simp only [price,K,depth]; omega
  have bad := Range.excludes (B.map e) (j:=9) (by decide) (extra P (raise0 nine)).arithmetic
    (pad (extra P gt) (by decide)) no
  apply bad.impI.classical.enlarge _ (by decide)
  have := entrySize (k:=1) (by decide) S N z a
  simp only [P,price,K,depth]; omega

variable (site : GrammarSite Γ G s Λ A H S) (η : Nat → Fin n)
include site

theorem GrammarSite.binaryCase :
    (TreeRule.lt (.lit 4) (.var 16) (.lt (.var 16) (.lit 9)
      (.seen 1 (.var 15) (.lit 0) (.var 17) (.seen 1 (.var 15) (.lit 0) (.var 18)
        (.hit 1 (.var 15) (.lit 0) (pair (.var 16) (pair (.var 17) (.var 18)))))))).Valid Γ S η := by
  intro l t el et low t' r et' er high
    N u x en eu ex hx N' v y en' ev ey hy N'' z a en'' ez ea
  cases et; cases et'; cases en; cases en'; cases en'' with | var _ nn =>
  cases ex with | var _ xn =>
  cases ey with | var _ yn =>
  cases el with | lit _ _ hl =>
  cases er with | lit _ _ hr =>
  refine gateCases site.book.basis hl hr low high ?_
  intro gate
  let L := entryF 1 S (η 15) z (η 17)
  let R := entryF 1 S (η 15) z (η 18)
  let T := numeralF (η 16) gate.tag
  let Δ := R :: L :: T :: Γ
  let e := Force.comp (Force.addContext Γ T)
    (Force.comp (Force.addContext (T::Γ) L) (Force.addContext (L::T::Γ) R))
  have lx := site.rezero η eu ez hx
  have ry := site.rezero η ev ez hy
  have p := site.map e
  suffices out : Pf Δ (entryF 1 S (η 15) z a) (Work+30000) from
    pad ((out.inlineProof (extra L (extra T ry))).inlineProof (extra T lx)) (by decide)
  refine writeFormula (combinedSize (Rest.small.trans (by decide))) p.book.basis p.dom p.law
    (DecoderArithmetic.Values.num e nn) (ez.map e).numeric (ea.map e).numeric ?_
  intro m Θ f j b σ w o live row nN nz zero na nb nw no assigned
  have q := p.map j
  have J := Force.comp e j
  have label := carry j (get (Γ:=Δ) (p:=T) (d:=0)
    (.tail _ (.tail _ List.mem_cons_self)))
  have left := carry j (get (Γ:=Δ) (p:=L) (d:=0) (.tail _ List.mem_cons_self))
  have right := carry j (get (Γ:=Δ) (p:=R) (d:=0) List.mem_cons_self)
  unfold T at label
  rw [Line.rename_num] at label
  unfold L at left
  rw [entryMap] at left
  unfold R at right
  rw [entryMap] at right
  cases ea.map J with
  | pair t link _ pr =>
    cases t
    cases link with
    | pair x y _ pair =>
      cases x; cases y
      exact pad (binary q.book q.reg q.add q.fixed q.law gate label (raise0 pair) (raise0 pr)
        row live nN nz zero (raise0 (DecoderArithmetic.Values.num J xn))
        (raise0 (DecoderArithmetic.Values.num J yn)) na nw no left right assigned) (by decide)

end Truth
end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan
end
