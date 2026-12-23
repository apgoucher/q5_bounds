import Q5Bounds.Q5.Lower.Thirteen
import Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryExclusion
import Q5Bounds.Q5.Lower.LeastWitness
import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureHuge
import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureSupport
import Q5Bounds.Q5.Lower.Frontend.ForcingMeasureRestrict
import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureRestriction
import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureReturn
import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureFiber
import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureSlice
import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureProofProfile
import Q5Bounds.Q5.Lower.Frontend.CodeSitePowerFullRoster
import Q5Bounds.Q5.Lower.Frontend.CodeSiteWindow
import Q5Bounds.Q5.Lower.Frontend.CodeJointRowAdjunction
import Q5Bounds.Q5.Lower.Frontend.CodeJointRowAssembly

/-! # The maximum least witness at the first crossing of period 32

The explicit bounded reflection deduction works uniformly in the numerical
request. Its cost is independent of the table chosen to run the proof. -/

namespace Q5Bounds.Q5
open Lower

/-- A fixed allowance for the three pieces of the reflection derivation.
This is independent of the code being verified. -/
def decoderBudget : Nat := 2^256

set_option exponentiation.threshold 512 in
private theorem decoder_fits : decoderBudget + 106 ≤ allowance := by decide

open Frontend.Source.Forcing.Realize.Critical in
/-- The fully priced source deduction. The graph, arithmetic decoder and
forcing construction do not depend on the table used to run it. -/
abbrev ReflectionProof :=
  Frontend.Source.Deduction context conclusion (decoderBudget + 101) (decoderBudget + 101)

open Frontend.SetProof in
private theorem derive_set_proof
    {Ω : List (LaverWA0.HF.Formula 1)} (facts : Background Ω)
    (proofs : Three Ω) (calibration : Calibration) :
    ReflectionProof :=
  proofs.compile facts calibration

open Frontend.SetProof LaverWA0 in
private theorem derive_setup
    {Ω : List (HF.Formula 1)} {Ξ : List (HF.Formula 5)}
    (background : Background Ω)
    (proofs : SetupProofs (withCollection Ω) Ξ) :
    ReflectionProof :=
  derive_set_proof background.withCollection.setup proofs.three Iteration.groundCalibration

open Frontend.SetProof Frontend.SetProof.Search.Reflection.Operation.Forward LaverWA0 in
private theorem derive_registered
    {Ω : List (HF.Formula 1)} (background : Background Ω)
    (rs : List GroundRules.Rule) (ps : List (HF.Formula 5))
    (small : ∀ p ∈ ps, GraphKit.depth p ≤ 210)
    (initial : Nonempty (Joint.Lookup.Plan (Joint.Lookup.register rs ps Ω)))
    (graphs : Joint.Symmetry.Image.Direct (Joint.Lookup.inserted (Joint.Lookup.register rs ps Ω)))
    (tests : Row.Rejection.TestsFor (Joint.adjoinF :: Joint.Lookup.rows (DecoderLookup.tests ++ ps))) :
    ReflectionProof :=
  derive_setup
    (Joint.Mono.imageInput (DecoderLookup.background (Joint.Lookup.registered rs small background)))
    (Joint.Lookup.withAdjunction small initial
      (Joint.Symmetry.Image.orders (Joint.Symmetry.Image.construction graphs)) tests)

open Frontend.SetProof Frontend.SetProof.Search.Reflection.Operation.Forward LaverWA0 in
private theorem derive_graph_equations
    {Ω : List (HF.Formula 1)} (background : Background Ω)
    (rs : List GroundRules.Rule)
    (initial : Nonempty (Joint.Lookup.Plan
      (Joint.Symmetry.Image.selected rs Row.Rejection.registrations Ω))) :
    ReflectionProof :=
  derive_registered (Joint.Symmetry.Image.fundAll background)
    (Joint.Symmetry.Image.graphRules ++ rs) Row.Rejection.registrations Row.Rejection.smallRegistrations
    initial (Joint.Symmetry.Image.direct rs Row.Rejection.registrations Ω) Row.Rejection.DecoderChecks.tests

open Frontend.SetProof Frontend.SetProof.Search.Reflection.Operation.Forward
  Frontend.SetProof.Prepared.Bearing.HeadSite LaverWA0 in
private theorem derive_graph_and_stages
    {Ω Λ : List (HF.Formula 1)} {G : HF.Formula 1}
    (background : Background Ω) (levels : GraphCollect.Assemble.Levels)
    (pins : Force.Pf (Five.context (Joint.Lookup.target (Joint.Lookup.site Ω)))
      (Prepared.telescope 19 2 Five.Four) (2^253-3307))
    (work : Joint.Lookup.Work Ω Λ G) :
    ReflectionProof :=
  derive_graph_equations (Joint.Lookup.seedBackground
    (Joint.Lookup.endowedBackground background levels)) []
    (Joint.Lookup.assemble work pins)

open Frontend.SetProof Frontend.SetProof.Search.Reflection.Operation.Forward
  Frontend.SetProof.Prepared.Bearing.HeadSite LaverWA0 in
private theorem derive_initial_segment
    {Ω Λ : List (HF.Formula 1)} {Δ : List (HF.Formula 0)}
    (background : Background Ω)
    (segment : GraphCollect.Assemble.Gap.Segment)
    (pins : Force.Pf (Five.context (Joint.Lookup.target (Joint.Lookup.site Ω)))
      (Prepared.telescope 19 2 Five.Four) (2^253-3307))
    (tests : Joint.Lookup.Listing.Tests Ω)
    (sizes : ∀ u ∈ Λ, GraphKit.depth u ≤ 2^246)
    (supply : ∀ u ∈ Λ, Force.Pf (Prepared.localAt
      (Joint.Lookup.target (Joint.Lookup.site Ω)) Prepared.Bearing.HeadSite.R)
      (Force.tr Prepared.location 0 Prepared.checkSlots u) Force.floorHeight)
    (paid : ∀ p ∈ Δ, closedAtInput p ∈ Joint.Lookup.decoderAt Λ)
    (scheme : Prepared.Tag.SchemeRead Prepared.Tag.rankF (Joint.adjoinF :: Δ))
    (guard : Prepared.Comparison.Root.Guarded (Joint.Lookup.decoderAt Λ) Prepared.Tag.rankF)
    (tables : Prepared.Comparison.Root.Tables (Joint.Lookup.decoderAt Λ) Prepared.Tag.rankF) :
    ReflectionProof :=
  derive_graph_and_stages background (GraphCollect.Assemble.Gap.ofSegment segment) pins
    (Joint.Lookup.Work.atChosenRank (Joint.Lookup.Listing.atRankOf tests)
      sizes supply paid scheme
      (Prepared.Comparison.Root.answer guard (Prepared.Comparison.Root.toAnswer tables)))

open Frontend.SetProof Frontend.SetProof.Search.Reflection.Operation.Forward
  Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup
  Frontend.SetProof.Prepared.Bearing.HeadSite LaverWA0 in
private theorem derive_funded_tests
    {ps : List (HF.Formula 5)} (small : ∀ p ∈ ps, GraphKit.depth p ≤ 9000)
    (ranks : GraphCollect.Assemble.Gap.Early.Ranks)
    (rankLaws : Listing.Residual (Funded.inputs ps))
    (scheme : Prepared.Tag.Scheme.Rules Prepared.Tag.rankF (Joint.adjoinF :: Funded.extra ps))
    (positive : Prepared.Comparison.Root.Semantic (Funded.decoder ps) Prepared.Tag.rankF) :
    ReflectionProof :=
  derive_initial_segment (Λ:=localTables (Funded.predicates ps)) (Δ:=Funded.extra ps)
    (Funded.background small) (GraphCollect.Assemble.Gap.Early.install ranks)
    (Funded.pins ps)
    rankLaws.tests (localSizes (Funded.sizes small))
    (localSupply (Funded.sizes small) Funded.start) closesPaid (Funded.scheme scheme)
    Funded.guard (Prepared.Comparison.Root.toTables positive)

open Frontend.SetProof Frontend.SetProof.Search.Reflection.Operation.Forward
  Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup
  Frontend.SetProof.Prepared.Bearing.HeadSite LaverWA0 in
private theorem derive_rank_and_decoder
    {ps : List (HF.Formula 5)} (small : ∀ p ∈ ps, GraphKit.depth p ≤ 9000)
    (graph : GraphCollect.Assemble.Gap.Early.Index.DC.Pending)
    (rankLaws : Listing.Remaining (Funded.inputs ps))
    (positive : Funded.Positive ps) :
    ReflectionProof :=
  derive_funded_tests small graph.ranks
    (rankLaws.residual Funded.regular Funded.powerPaid Funded.recodePaid Funded.selectorPaid
      (Listing.omega Funded.numerals) Funded.unionPaid)
    Funded.verified (Funded.positive positive).semantic

open Frontend.SetProof Frontend.SetProof.Search.Reflection.Operation.Forward
  Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup
  Frontend.SetProof.Prepared.Comparison.Root LaverWA0 in
private theorem derive_heads_and_scan
    {ps : List (HF.Formula 5)} (small : ∀ p ∈ ps, GraphKit.depth p ≤ 9000)
    (graph : GraphCollect.Assemble.Gap.Early.Index.DC.Pending)
    (lower : Listing.Power.Recode.AtHead (Funded.inputs ps))
    (upper : Listing.Upper.AtHead (Funded.inputs ps))
    (coll : Listing.Test (Funded.inputs ps) Prepared.Tag.collectionF)
    (sel : Listing.Transversal.WindowChecks (Funded.inputs ps))
    (measure : Listing.AfterPowers ps)
    (scan : ScanTables (Joint.adjoinF :: Funded.extra ps) Prepared.Tag.rankF
      (Proof.combined Proof.Rest.rest)) :
    ReflectionProof :=
  derive_rank_and_decoder small graph (Funded.ofWindow lower upper coll sel measure)
    (Funded.ofScan scan)

open Frontend.SetProof Frontend.SetProof.Search.Reflection.Operation.Forward
  Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup
  Frontend.SetProof.Prepared.Comparison.Root LaverWA0
  Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC in
private theorem derive_paths_and_rank
    (paths : Exclusion) :
    ReflectionProof :=
  let tests := Listing.SeedTests.filters
  let history : Listing.Power.Recode.Common.HistoryClosure (Funded.inputs (Funded.comparison tests)) :=
    Listing.Power.Recode.Common.MixedHistory.Projected.closure Funded.projectionPaid
  let decision : Listing.Power.Recode.Common.Simultaneous (Funded.inputs (Funded.comparison tests)) :=
    Listing.Power.Recode.Common.simultaneous
      (Listing.Power.Recode.Common.ofQuotient
        ⟨Funded.checkPaid, Funded.normalPaid, Funded.historyPaid, Funded.checkLowPaid⟩
        Funded.selectorCoordinate (Listing.Power.Recode.Common.byTables Funded.quotientPaid
          (history.byRows (Listing.Power.Recode.Common.goodRun Funded.goodRunPaid))))
  let scope : Listing.Collection.Cross.WithScope (Funded.inputs (Funded.comparison tests)) :=
    Listing.Collection.Cross.withScope Funded.collectionPaid
  let action : Listing.Collection.Action (Funded.inputs (Funded.comparison tests)) :=
    Listing.Collection.Cross.graphAction Measure.Pinned.Signed.Calc.run Funded.collectionPaid scope
  let tools := Listing.SeedTests.Transport.funded Listing.SeedTests.profile
  let high : Listing.Upper.AtHead (Funded.inputs Listing.SeedTests.profile) :=
    Listing.Power.Recode.Common.upperHead decision
  let low : Listing.Power.Recode.AtHead (Funded.inputs Listing.SeedTests.profile) :=
    Listing.Power.Recode.Common.lowerHead decision
  have up : Listing.SeedTests.Back.Pass := fun i j => Listing.Collection.Cross.High.upHuge i j
  let seed := Listing.SeedTests.outstanding
    (Listing.SeedTests.Fiber.required Listing.SeedTests.fiberPaid tools.run tools.rooms tools.paid)
    (Listing.SeedTests.SupportedIndex.required Listing.SeedTests.supportPaid tools.run tools.rooms tools.paid)
    (Listing.SeedTests.Restriction.required low (fun s => Measure.Restrict.downAt s))
    (Listing.SeedTests.Back.first high tools up) (Listing.SeedTests.Back.next high tools up)
    (Listing.SeedTests.Slices.required Listing.SeedTests.slicesPaid tools.run tools.rooms tools.paid)
  derive_heads_and_scan (Funded.comparisonSmall Listing.SeedTests.filtersSmall)
    (pendingOfExclusion paths)
    low high (Listing.Collection.ofAction high action)
    Listing.Transversal.windows
    (seed.afterPowers Listing.SeedTests.imagesPaid Funded.graphEdgePaid Measure.Pinned.Signed.Calc.run scope
      Funded.collectionPaid Listing.SeedTests.orderUp)
    Funded.scanTables

open Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC in
/-- The fixed deduction of uniform reflection, before choosing a table. -/
theorem bounded_reflection : ReflectionProof :=
  derive_paths_and_rank Exclusion.PathName.Enumeration.exclusion

/-- One smaller table funds the fixed deduction for every numerical request.
Its order is strictly below the last zero of the column-64 test. -/
theorem q5_witness_table (h : ∃ d, 32 ≤ period d 1) :
    ∃ m, 0 < m ∧ m < Two.Small.bound tables (q5 h) ∧
      Two.Small.bound tables (q5 h) < q5 h ∧ WitnessBound ZFCsuperTwo m symbolLimit := by
  have hm := firstTable h
  obtain ⟨a,b,c,e⟩ := thresholdActions tables (q5 h) hm
  have live := a.trans (b.trans (c.trans e))
  obtain ⟨m,low,pay⟩ := Two.Small.belowBound (F := tables) hm live
  have funds : Two.Pays m symbolLimit := pay
  exact ⟨m, funds.pos, low, live, Frontend.Source.Forcing.Realize.Critical.positive
    (k := decoderBudget+101) funds allowance_le_limit decoder_fits bounded_reflection⟩

theorem q5_witness_limit (h : ∃ d, 32 ≤ period d 1) :
    WitnessBound ZFCsuperTwo (q5 h) symbolLimit := by
  obtain ⟨_,_,a,b,w⟩ := q5_witness_table h
  exact WitnessBound.mono w (a.trans b).le le_rfl

set_option exponentiation.threshold 2048 in
/-- Every proof of the specified size supplies a standard witness below
the first index where the period reaches 32. -/
theorem q5_witness_bound (h : ∃ d, 32 ≤ period d 1) :
    WitnessBound ZFCsuperTwo (q5 h) (Hierarchy.fastEpsilon (2^2046)) :=
  WitnessBound.mono (q5_witness_limit h) le_rfl epsilon_le_limit

end Q5Bounds.Q5
