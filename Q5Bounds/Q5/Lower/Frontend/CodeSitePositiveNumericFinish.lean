import Q5Bounds.Q5.Lower.Frontend.CodeSitePositiveNumericSingleHead
import Q5Bounds.Q5.Lower.Frontend.CodeSiteTagUnwrap

/-! # Preparing the final comparison from two sets of row laws

The choice of the two sets needs only the supplied rank and the
numerical registers. The proof of the positive answer is applied to
the transported stack after both sets have been chosen.
-/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open GraphKit (depth)
open Strong (Pf carry)
open Search.Reflection.Operation.Forward.Joint (adjoinF)
open HistoryAgreement (background)
open Row.Rejection.Probe.Logic.Finite (multipleTest productTest)
open private HistoryAgreement.inputsToHistory
  from Q5Bounds.Q5.Lower.Frontend.CodeHistoryAgreementPrepared
variable {Ω : List (HF.Formula 1)} {Λ : List (HF.Formula 0)} {G good : HF.Formula 1}

/-- Simultaneous existence of the emission and syntax sets. Neither
the initial assignment nor a proof of truth occurs in the premises. -/
def ScanTables (Λ : List (HF.Formula 0)) (G good : HF.Formula 1) : Prop :=
  ∀ {n} {Γ : List (HF.Formula n)} {s : Fin 6 → Fin n}, Tag.Supplied Γ G s Λ →
    ∀ x b u w, Pf Γ (number (s 1)) 0 → Pf Γ (number (s 5)) 0 →
      Pf Γ (number x) 0 → Pf Γ (number b) 0 → Pf Γ (number u) 0 → Pf Γ (number w) 0 →
    (∀ {m} {Δ : List (HF.Formula m)} {g : Fin n → Fin m}, Force.extend g Γ Δ →
      ∀ H S,
        Index.Emission Δ member (fun _ => H) (g (s 1)) (g x) (g b) (g u) (g w) →
        Index.Grammar Δ member (fun _ => S) (g (s 1)) (g x) (g (s 5)) (g w) →
        FormulaAnswer Δ good H S (g (s 2)) (g (s 4)) (g (s 3)) →
        Pf Δ .bot (2^244+2^238)) → Pf Γ .bot (2^244+2^239)

theorem prepareOfTables (sg : depth good ≤ 1000)
    (inc : ∀ p ∈ Λ, closedAtInput p ∈ Ω) (add : adjoinF ∈ Λ)
    (common : RawSeparate.sepF multipleTest ∈ Λ)
    (product : RawSeparate.sepF productTest ∈ Λ)
    (test : RawSeparate.sepF member ∈ Λ)
    (single : ∀ {n} {Γ : List (HF.Formula n)} {s : Fin 6 → Fin n},
      Tag.Supplied Γ G s Λ → HeadLaw Γ good)
    (tables : ScanTables Λ G good) : Prepare Ω G good := by
  intro n Γ ρ x z p u a ν i core nX nr b nb zero _ w τ head stack live nw pos use
  have frame : Tag.Supplied Γ G (ρ ∘ Prepared.slots) Λ := by
    refine ⟨core.book,?_⟩
    intro r hr
    apply DecoderArithmetic.Values.closedMap
      (Force.comp (HistoryAgreement.inputsToHistory (background Ω) G) i)
    exact List.mem_append_right _ (inc r hr)
  have paid : Registered Γ member :=
    ⟨frame.laws _ common,frame.laws _ product,frame.laws _ test,by decide⟩
  refine tables frame x b u w nX nr core.nx nb core.nu nw ?_
  intro m Δ g e H S emit grammar formula
  refine use e H S ⟨paid.map e,emit,grammar⟩ ?_
  have f := frame.map e
  have q := core.map e
  have st := carry e stack
  rw [Order.renameOrdered] at st
  have positive := carry e pos
  rw [Row.MP.satMap] at positive
  intro k Θ h child seen
  exact decodeOfFormula sg f.toBook (f.laws _ add) q.nz (Index.liftNum e zero)
    q.nx (Row.MP.numMap e nb) (Row.MP.numMap e nw) (carry e head) st (carry e live)
    positive (headAnswerOfSingle f.basis (f.laws _ add) sg (single f)) formula child seen

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root
end
