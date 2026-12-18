import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericConstruct
import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericGateConstantSat
import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericVariable
import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericGateNegation

import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericTrackZero

/-! # Constructor proofs for the numerical comparison set

Each case receives concrete arithmetic evaluations of the constructor
and the entries of its children. The sets H and S stay fixed as the
context grows inside the row writers.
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

open MatrixEval (E bvar)
open MatrixEval.Coding (pair)
open Index.Grammar (TreeRule)
open Strong (K)

structure GrammarSite (Γ : List (HF.Formula n)) (G : HF.Formula 1) (s : Fin 6 → Fin n)
    (Λ : List (HF.Formula 0)) (A H S : Fin n) : Prop where
  book : Tag.Supplied Γ G s Λ
  reg : Registered Λ
  add : adjoinF ∈ Λ
  paid : Row.Rejection.Term.law ∈ Λ
  dom : Least.Domain Γ (s 2) A
  fixed : Least.Fixed Γ Index.Emit.operator A (s 2) (s 2) (s 2) H
  law : Pf Γ (Strong.law (test (combined Rest.rest) (term (combined Rest.rest)))
    A S (four H (s 2) (s 4) (s 3))) 0

variable (site : GrammarSite Γ G s Λ A H S) (η : Nat → Fin n)
include site

theorem GrammarSite.map {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}
    (e : Force.extend f Γ Δ) : GrammarSite Δ G (f ∘ s) Λ (f A) (f H) (f S) := by
  have law := carry e site.law
  rw [Strong.renameLaw, Source.Forcing.Decoder.four_map] at law
  exact ⟨site.book.map e,site.reg,site.add,site.paid,site.dom.map e,site.fixed.map e,law⟩

omit site in
theorem raise0 {p : HF.Formula n} (a : AddSeed.Pf Γ p 0) : Pf Γ p 0 :=
  a.enlarge (by decide) le_rfl

theorem GrammarSite.constantCase (v : Bool) :
    (TreeRule.hit 1 (.var 15) (.lit 0) (pair (.lit (truthTag v)) (.lit 0))).Valid Γ S η := by
  intro N z x eN ez ex
  refine pad (writeFormula (combinedSize (Rest.small.trans (by decide))) site.book.basis
    site.dom site.law eN.numeric ez.numeric ex.numeric ?_) (by decide)
  intro m Δ f j b σ y o live row _ _ _ nx nb ny no _
  cases ex.map j with
  | pair tag zero _ pr =>
    cases tag with
    | lit _ _ ht =>
      cases zero with
      | lit _ _ hw =>
        exact pad (constant (site.book.map j) site.reg site.add (site.fixed.map j) v (raise0 ht)
          (raise0 hw) (raise0 pr) row live nx nb ny no) (by decide)

theorem GrammarSite.variableCase :
    (TreeRule.lt (.var 17) (.var 15) (.hit 0 (.var 15) (.var 16)
      (bvar (MatrixEval.Table.plus (.var 17) (.var 16))))).Valid Γ S η := by
  intro i N ei eN lt u w x eu ew ex
  cases ei with | var _ ni =>
  cases eN; cases eu; cases ew
  refine pad (writeTerm (combinedSize (Rest.small.trans (by decide))) site.book.basis
    site.dom site.law (by assumption) (by assumption) ex.numeric ?_) (by decide)
  intro m Δ f j σ a live _ _ _ _ valid
  cases ex.map j with
  | pair zero add _ pr =>
    cases zero with
    | lit _ _ hz =>
      cases add with
      | add i w _ sum =>
        cases i; cases w
        exact variableOutput (site.book.map j) (site.fixed.map j) live valid
          (raise0 (DecoderArithmetic.Values.num j ni)) (carry j lt)
          (raise0 sum) (raise0 hz) (raise0 pr)

theorem GrammarSite.zeroCase :
    (TreeRule.hit 0 (.var 15) (.var 16) (MatrixEval.zero E)).Valid Γ S η := by
  intro N w x eN ew ex
  refine pad (writeTerm (combinedSize (Rest.small.trans (by decide))) site.book.basis
    site.dom site.law eN.numeric ew.numeric ex.numeric ?_) (by decide)
  intro m Δ f j σ a _ _ _ _ _ _
  exact zeroEval (σ:=σ) (N:=f N) (w:=f w) (site.book.map j) site.reg site.add
    site.paid (site.fixed.map j) (ex.map j)

open private Index.Emit.shiftEntry from Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericEmitConnectives

/-- A child and its parent can use distinct names for the same zero. -/
theorem GrammarSite.rezero (u : Index.Eval Γ η (.lit 0) w)
    (v : Index.Eval Γ η (.lit 0) z) (child : Pf Γ (entryF 1 S N w x) 0) :
    Pf Γ (entryF 1 S N z x) (2^230) := by
  cases u with | lit _ _ hu =>
  cases v with | lit _ _ hv =>
  have B := site.book.basis
  have h := Row.MP.Witness.Reach.Pure.zeroUnique (x:=w) (y:=z) B hu.arithmetic hv.arithmetic
  exact Index.Emit.shiftEntry B child
    (pad (Order.AtRank.refl (k:=K) (by decide) B.eq N) (by decide))
    (h.enlarge (by decide) (by decide))
    (pad (Order.AtRank.refl (k:=K) (by decide) B.eq x) (by decide))

theorem GrammarSite.negationCase :
    (TreeRule.seen 1 (.var 15) (.lit 0) (.var 17)
      (.hit 1 (.var 15) (.lit 0) (pair (.lit 4) (.var 17)))).Valid Γ S η := by
  intro N u x eN eu ex child N' z a eN' ez ea
  cases ex with | var _ xn =>
  cases eN; cases eN' with | var _ nn =>
  have h := site.rezero η eu ez child
  let P := entryF 1 S (η 15) z (η 17)
  let e := Force.addContext Γ P
  have t := site.map e
  suffices q : Pf (P::Γ) (entryF 1 S (η 15) z a) (Work+30000) from
    pad (q.inlineProof h) (by decide)
  refine writeFormula (combinedSize (Rest.small.trans (by decide))) t.book.basis
    t.dom t.law (DecoderArithmetic.Values.num e nn) (ez.map e).numeric (ea.map e).numeric ?_
  intro m Δ f j b σ y o live row nN nz zero na nb ny no assigned
  have r := t.map j
  have g := carry j (get (Γ:=P::Γ) (p:=P) (d:=0) List.mem_cons_self)
  unfold P at g
  rw [entryMap] at g
  have l := Force.comp e j
  cases ea.map l with
  | pair tag v _ pr =>
    cases tag with | lit _ _ ht =>
    cases v
    exact pad (negation r.book r.reg r.add r.fixed r.law (raise0 ht) (raise0 pr) row live nN nz
      zero (raise0 (DecoderArithmetic.Values.num l xn)) na nb ny no g assigned) (by decide)

end Truth
end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan
end
