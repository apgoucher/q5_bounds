import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericAnswer
import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericLeastScan
import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericGrammar
import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericEmit
import Q5Bounds.Q5.Lower.Frontend.CodeSitePositiveNumericFinish

/-! # Construct the two comparison sets in one scope

Separate the least set of emissions, then use that very set as the
first parameter of the grammar criterion. The formula part of this
criterion supplies the numerical answer. No extra soundness assumption
on either scanner is used.
-/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan
open Q5Bounds.Q5.Lower
open LaverWA0 CodeInduction
open GraphKit (depth)
open Strong (Pf pad)
open Source.Forcing.Decoder (four four_map)
open Row.MP.Witness.Reach (Base)
open HistoryAgreement.Graph (Ground)
variable {n : Nat} {Γ : List (HF.Formula n)} {s : Fin 6 → Fin n}
    {Λ : List (HF.Formula 0)} {G good : HF.Formula 1} {O R : HF.Formula 5}

/-- The three Separation instances used to construct the answer sets. -/
structure Filters (Λ : List (HF.Formula 0)) (good : HF.Formula 1) (O R : HF.Formula 5) : Prop where
  small : depth O ≤ 8400
  term : depth R ≤ 3000
  positive : Greatest.check true 1 O = true
  meet : RawSeparate.sepF (Least.family O) ∈ Λ
  step : RawSeparate.sepF O ∈ Λ
  grammar : RawSeparate.sepF (Truth.test good R) ∈ Λ

/-- The two closure proofs are local to their respective sets. They see
the full equations even after the second separation. -/
def EmissionRules (O : HF.Formula 5) : Prop :=
  ∀ {n} {Γ : List (HF.Formula n)} {U A H},
    Base Γ → Ground Γ U → Least.Domain Γ U A → Least.Fixed Γ O A U U U H →
    Index.EmissionClosed Γ H

def SyntaxRules (Λ : List (HF.Formula 0)) (G good : HF.Formula 1) (O R : HF.Formula 5) : Prop :=
  ∀ {n} {Γ : List (HF.Formula n)} {s : Fin 6 → Fin n} {A H S : Fin n},
    Tag.Supplied Γ G s Λ → Least.Domain Γ (s 2) A → Least.Fixed Γ O A (s 2) (s 2) (s 2) H →
    Pf Γ (Strong.law (Truth.test good R) A S (four H (s 2) (s 4) (s 3))) 0 →
    Index.Grammar.Closed Γ S

open private Line.rename_ex from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

/-- Instantiate a registered Separation axiom at the domain and four
parameters of this stage. -/
private theorem separate {P : HF.Formula 5}
    (site : Tag.Supplied Γ G s Λ) (paid : RawSeparate.sepF P ∈ Λ)
    (size : depth P ≤ 9000) (X : Fin n) (σ : Fin 4 → Fin n) :
    Pf Γ (Strong.subset P X σ) 10 := by
  have a := site.laws _ paid
  rw [Strong.sepShape] at a
  have room : price (Strong.subset P 0 (Fin.succ : Fin 4 → Fin 5)) + 20 ≤ Strong.K := by
    rw [price,Least.setDepth]
    unfold Strong.K
    omega
  have t := Iteration.applyFive (p:=Strong.subset P 0 Fin.succ) (k:=Strong.K) a room (Fin.cases X σ)
  rw [Strong.subset,Line.rename_ex,Strong.renameLaw] at t
  exact t

theorem tables (sg : depth good ≤ 1000) (f : Filters Λ good O R)
    (emit : EmissionRules O) (syntaxRules : SyntaxRules Λ G good O R) :
    ScanTables Λ G good := by
  intro n Γ s site x b u w _ _ _ _ _ _ go
  have so := f.small
  have sr := Truth.size sg f.term
  refine pad (Least.withDomain (d:=2^244+2^238+10000) site (Q:=.bot)
    (of_decide_eq_true rfl) ?_) (by decide)
  intro m Δ g eg A dom
  have h := site.map eg
  have meet := separate h f.meet (by rw [Least.familyDepth]; omega) A
    (four A (g (s 2)) (g (s 2)) (g (s 2)))
  refine pad (Least.withLeast (d:=2^244+2^238+1000) (Q:=.bot) h (so.trans (by decide))
    (Least.ofPositive (so.trans (by decide)) f.positive) dom.live meet ?_ (of_decide_eq_true rfl) ?_) (by decide)
  · intro l Θ i ei H _
    exact separate (h.map ei) f.step (so.trans (by decide)) (i A)
      (four H (i (g (s 2))) (i (g (s 2))) (i (g (s 2))))
  intro l Θ i ei H fixed
  have j := h.map ei
  have sep := separate j f.grammar (sr.trans (by decide)) (i A)
    (four H (i (g (s 2))) (i (g (s 4))) (i (g (s 3))))
  refine pad (Least.openSet (d:=2^244+2^238) (Q:=.bot) j (sr.trans (by decide))
    (dom.map ei).live sep (of_decide_eq_true rfl) ?_) (by decide)
  intro z Ξ k ek S _ law
  rw [four_map] at law
  have a := j.map ek
  have d := (dom.map ei).map ek
  have e := fixed.map ek
  have E : Index.EmissionClosed Ξ (k H) := emit a.basis a.ground d e
  have L : Index.Grammar.Closed Ξ S := syntaxRules a d e law
  exact go (Force.comp (Force.comp eg ei) ek) (k H) S (Index.emission a.basis E)
    (Index.Grammar.checked a.basis L _ _ _ _) (Truth.formulaAnswer sg f.term a.ground law)

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan
end
