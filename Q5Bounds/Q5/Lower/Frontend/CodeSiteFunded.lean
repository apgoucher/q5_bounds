import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureGraphRule
import Q5Bounds.Q5.Lower.Frontend.CodeSiteRankCollectionRules
import Q5Bounds.Q5.Lower.Frontend.CodeSitePowerRunRule
import Q5Bounds.Q5.Lower.Frontend.CodeSitePowerShortKeys
import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureRankRule
import Q5Bounds.Q5.Lower.Frontend.CodeSiteWindowDescentRule
import Q5Bounds.Q5.Lower.Frontend.CodeSitePowerCommonRows
import Q5Bounds.Q5.Lower.Frontend.CodeHeadNormalize
import Q5Bounds.Q5.Lower.Frontend.ForcingMeasureLevels
import Q5Bounds.Q5.Lower.Frontend.CodeHeadHistory
import Q5Bounds.Q5.Lower.Frontend.CodeSiteSelectorStageSetup
import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureCompareLaws
import Q5Bounds.Q5.Lower.Frontend.ForcingCheckLowRules
import Q5Bounds.Q5.Lower.Frontend.CodeSiteBoundedSelector
import Q5Bounds.Q5.Lower.Frontend.CodeSitePositiveNumericFinish
import Q5Bounds.Q5.Lower.Frontend.CodeSitePositiveProofRows
import Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemeRemaining
import Q5Bounds.Q5.Lower.Frontend.CodeSiteRankPowerPositive
import Q5Bounds.Q5.Lower.Frontend.CodeSiteRankUnionFilter
import Q5Bounds.Q5.Lower.Frontend.CodeRowTermInductBase
import Q5Bounds.Q5.Lower.Frontend.CodeSitePureInduction
import Q5Bounds.Q5.Lower.Frontend.CodeSiteRankOmegaRules
import Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseMeeting
import Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseSecondLift
import Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseTriggerBoth
import Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseBuild
import Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseCollectCore
import Q5Bounds.Q5.Lower.Frontend.CodeSiteRegisters
import Q5Bounds.Q5.Lower.Frontend.CodeSitePositiveGuard
import Q5Bounds.Q5.Lower.Frontend.CodeTableInductionAnswer
import Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemeRules
import Q5Bounds.Q5.Lower.Frontend.ForcingGraphEarlyPack

/-! # Registering the graph and support instances at one site

The ground side pays for the two mixed conditions and for both common
bounds, Union, Foundation and the low names of the finite ordinals.
The decoder also pays for term totality and the two schema filters.
The predicate list can be extended for the final arithmetic comparison.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Funded
open Q5Bounds.Q5.Lower
open LaverWA0
open CodeInduction
open Force
open GraphKit (depth)
open Prepared.Bearing.HeadSite
open Prepared.Tag (rankF)
open GroundRules (Rule)
variable {ps : List (HF.Formula 5)}

def rankRegistrations :=
  Listing.Power.rule :: Listing.Power.Recode.rule ::
    Listing.Regularity.registration :: (Listing.Union.rules ++
    (Listing.omegaRules ++ (Five.Mixing.rules ++ Five.Mixing.Collect.rules)))
def registrations :=
  Listing.Transversal.selection.rule :: Listing.Transversal.possible.rule :: rankRegistrations
def headRules := HeadForcing.Normal.rows.rule :: HeadForcing.Dependent.Transition.test.rule ::
  Listing.Transversal.coordinateRule :: Listing.Transversal.firstRule :: Listing.Transversal.descentRule ::
    (Measure.Seed.Support.Pick.Comparison.rules ++
      (Hierarchy.FirstHead.CheckLow.rules ++ Listing.Power.Recode.Common.quotientRules))
def headInputs := GroundRules.install headRules (HeadForcing.checkLaw :: Measure.Seed.Support.Pick.addFilters [])
def further :=
  Listing.Checked.rankRule ::
  Listing.Power.Recode.Common.goodRunRule ::
  Listing.SeedTests.GraphTable.edge.rule ::
  (Listing.Power.Recode.Common.MixedHistory.Projected.allFees ++ Listing.Collection.rules)
def start := GroundRules.install (registrations ++ further) headInputs
def predicates (ps : List (HF.Formula 5)) := schemaTables ++
  (Row.Rejection.Term.test :: Prepared.Tag.Scheme.sepFilter :: Prepared.Tag.Scheme.Coll.H ::
    Prepared.Comparison.Root.member :: ps)
def inputs (ps : List (HF.Formula 5)) := Mono.Extra.install (predicates ps) start
def extra (ps : List (HF.Formula 5)) := closes (predicates ps)
def decoder (ps : List (HF.Formula 5)) := decoderAt (localTables (predicates ps))
def first (ps : List (HF.Formula 5)) := Five.initial (site (inputs ps))

theorem sizes (small : ∀ p ∈ ps, depth p ≤ 9000) :
    ∀ p ∈ predicates ps, depth p ≤ 9000 := by
  intro p h
  rcases List.mem_append.mp h with h | h
  · exact (schemaSizes p h).trans (by decide)
  rcases List.mem_cons.mp h with rfl | h
  · exact Row.Rejection.Term.testSize.le.trans (by decide)
  rcases List.mem_cons.mp h with rfl | h
  · exact Prepared.Tag.Scheme.sepFilterSize.trans (by decide)
  rcases List.mem_cons.mp h with rfl | h
  · exact Prepared.Tag.Scheme.Coll.Hdepth.trans (by decide)
  rcases List.mem_cons.mp h with rfl | h
  · exact of_decide_eq_true rfl
  exact small p h

theorem background (small : ∀ p ∈ ps, depth p ≤ 9000) : Background (inputs ps) :=
  Mono.Extra.background (sizes small)
    (GroundRules.background (registrations ++ further) (GroundRules.background _
      (HeadForcing.installChecks (Measure.Seed.Support.Pick.background (Ω:=[]) (fun _ h => by cases h)))))

theorem checkPaid : HeadForcing.checkLaw ∈ inputs ps :=
  List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ List.mem_cons_self))

private theorem atMeasure {p : HF.Formula 1} (h : p ∈ Measure.Seed.Support.Pick.addFilters []) :
    p ∈ Joint.augment (baseList (site (inputs ps))) := by
  have i : p ∈ inputs ps :=
    List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (.tail _ h)))
  exact .tail _ (.tail _ (.tail _ (.tail _ (List.mem_append_right _
    (Lookup.retained (.tail _ (.tail _ i)))))))

/-- Both selections use the same ground theory as the proof verifier. -/
theorem measureFilters :
    Measure.Seed.Support.Pick.FilterLaws (Joint.augment (baseList (site (inputs ps)))) :=
  ⟨atMeasure (Measure.Seed.Support.Pick.added []).left,
   atMeasure (Measure.Seed.Support.Pick.added []).right⟩

private theorem installedHead {r : Rule} (i : r ∈ headRules) :
    closedAtInput r.sentence ∈ inputs ps :=
  List.mem_append_right _ (List.mem_append_right _
    (GroundRules.installed i (HeadForcing.checkLaw :: Measure.Seed.Support.Pick.addFilters [])))

theorem normalPaid : closedAtInput HeadForcing.Normal.rows.rule.sentence ∈ inputs ps :=
  installedHead List.mem_cons_self

theorem historyPaid :
    closedAtInput HeadForcing.Dependent.Transition.test.rule.sentence ∈ inputs ps :=
  installedHead (.tail _ List.mem_cons_self)

theorem selectorCoordinate :
    closedAtInput Listing.Transversal.coordinateRule.sentence ∈ inputs ps :=
  installedHead (.tail _ (.tail _ List.mem_cons_self))

theorem firstPossible :
    closedAtInput Listing.Transversal.firstRule.sentence ∈ inputs ps :=
  installedHead (.tail _ (.tail _ (.tail _ List.mem_cons_self)))

theorem windowDescent :
    closedAtInput Listing.Transversal.descentRule.sentence ∈ inputs ps :=
  installedHead (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self))))

theorem comparisonPaid (r : Rule) (h : r ∈ Measure.Seed.Support.Pick.Comparison.rules) :
    closedAtInput r.sentence ∈ inputs ps :=
  installedHead (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (List.mem_append_left _ h))))))

theorem checkLowPaid (r : Rule) (h : r ∈ Hierarchy.FirstHead.CheckLow.rules) :
    closedAtInput r.sentence ∈ inputs ps :=
  installedHead (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (List.mem_append_right _
    (List.mem_append_left _ h)))))))

theorem quotientPaid (r : Rule) (h : r ∈ Listing.Power.Recode.Common.quotientRules) :
    closedAtInput r.sentence ∈ inputs ps :=
  installedHead (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (List.mem_append_right _
    (List.mem_append_right _ h)))))))

theorem selectorOfWindow (checked : Listing.Transversal.WindowChecks (inputs ps)) :
    Listing.Transversal.Setup (inputs ps) :=
  checked.setup selectorCoordinate

theorem headRulesAt {n} {Γ : List (HF.Formula n)} {α : Fin 19 → Fin n}
    (e : Force.extend α (expanded (target (site (inputs ps)))) Γ) :
    HeadForcing.Checks Γ ∧ GroundRules.Ready Γ [HeadForcing.Normal.rows.rule] ∧
      GroundRules.Ready Γ [HeadForcing.Dependent.Transition.test.rule] :=
  ⟨HeadForcing.atSite e checkPaid, Listing.BoundedName.receipt e normalPaid,
    Listing.BoundedName.receipt e historyPaid⟩

theorem installedAll {r : Rule} (h : r ∈ registrations) :
    closedAtInput r.sentence ∈ inputs ps :=
  List.mem_append_right _ (GroundRules.installed (List.mem_append_left _ h) headInputs)

private theorem additional {r : Rule} (h : r ∈ further) :
    closedAtInput r.sentence ∈ inputs ps :=
  List.mem_append_right _ (GroundRules.installed (List.mem_append_right _ h) headInputs)

theorem rankPaid :
    closedAtInput Listing.Checked.rankRule.sentence ∈ inputs ps :=
  additional List.mem_cons_self

theorem goodRunPaid :
    closedAtInput Listing.Power.Recode.Common.goodRunRule.sentence ∈ inputs ps :=
  additional (.tail _ List.mem_cons_self)

theorem graphEdgePaid :
    closedAtInput Listing.SeedTests.GraphTable.edge.rule.sentence ∈ inputs ps :=
  additional (.tail _ (.tail _ List.mem_cons_self))

theorem projectionPaid (r : Rule)
    (h : r ∈ Listing.Power.Recode.Common.MixedHistory.Projected.allFees) :
    closedAtInput r.sentence ∈ inputs ps :=
  additional (.tail _ (.tail _ (.tail _ (List.mem_append_left _ h))))

theorem collectionPaid (r : Rule) (h : r ∈ Listing.Collection.rules) :
    closedAtInput r.sentence ∈ inputs ps :=
  additional (.tail _ (.tail _ (.tail _ (List.mem_append_right _ h))))

theorem selectorPaid : closedAtInput Listing.Transversal.selection.rule.sentence ∈ inputs ps :=
  installedAll List.mem_cons_self

theorem possiblePaid : closedAtInput Listing.Transversal.possible.rule.sentence ∈ inputs ps :=
  installedAll (.tail _ List.mem_cons_self)

theorem installed {r : Rule} (h : r ∈ rankRegistrations) :
    closedAtInput r.sentence ∈ inputs ps := installedAll (.tail _ (.tail _ h))

theorem powerPaid : closedAtInput Listing.Power.rule.sentence ∈ inputs ps :=
  installed List.mem_cons_self

theorem recodePaid : closedAtInput Listing.Power.Recode.rule.sentence ∈ inputs ps :=
  installed (.tail _ List.mem_cons_self)

theorem regular : closedAtInput Listing.Regularity.registration.sentence ∈ inputs ps :=
  installed (.tail _ (.tail _ List.mem_cons_self))

theorem numerals : ∀ r ∈ Listing.omegaRules, closedAtInput r.sentence ∈ inputs ps :=
  fun _ i => installed (.tail _ (.tail _ (.tail _ (List.mem_append_right _ (List.mem_append_left _ i)))))

theorem unionPaid : ∀ r ∈ Listing.Union.rules, closedAtInput r.sentence ∈ inputs ps :=
  fun _ i => installed (.tail _ (.tail _ (.tail _ (List.mem_append_left _ i))))

theorem paid {r : Rule} (h : r ∈ Five.Mixing.rules ++ Five.Mixing.Collect.rules) :
    closedAtInput r.sentence ∈ endowed (inputs ps) :=
  .tail _ (.tail _ (installed (.tail _ (.tail _ (.tail _ (List.mem_append_right _ (List.mem_append_right _ h)))))))

theorem supportPaid :
    ∀ r ∈ Five.Mixing.Collect.rules, closedAtInput r.sentence ∈ first ps :=
  fun _ h => Five.keptInitial (Lookup.retained
    (paid (List.mem_append_right Five.Mixing.rules h)))

theorem conditions (one : Five.Mixing.FirstValid (first ps))
    (two : Five.Mixing.SecondValid (first ps)) :
    Pf (Five.context (target (site (inputs ps)))) (Prepared.telescope 19 2 Five.Four)
      (2^253-3307) :=
  Five.Mixing.assemble (Ω:=endowed (inputs ps))
    (fun _ i => paid (List.mem_append_left _ i)) one two

theorem pins (ps : List (HF.Formula 5)) :
    Pf (Five.context (target (site (inputs ps)))) (Prepared.telescope 19 2 Five.Four)
      (2^253-3307) :=
  conditions (Five.Mixing.firstValidOfMeeting supportPaid (Five.Mixing.meetsFirst _))
    (Five.Mixing.secondValidOfMeeting supportPaid (Five.Mixing.meetsSecond _)
      Five.Mixing.answersSecond)

theorem termPaid : Row.Rejection.Term.law ∈ adjoinF :: extra ps :=
  .tail _ (List.mem_map_of_mem (f:=RawSeparate.sepF)
    (List.mem_append_right schemaTables List.mem_cons_self))

theorem sepPaid : RawSeparate.sepF Prepared.Tag.Scheme.sepFilter ∈ adjoinF :: extra ps :=
  .tail _ (List.mem_map_of_mem (f:=RawSeparate.sepF)
    (List.mem_append_right schemaTables (.tail _ List.mem_cons_self)))

theorem collPaid : RawSeparate.sepF Prepared.Tag.Scheme.Coll.H ∈ adjoinF :: extra ps :=
  .tail _ (List.mem_map_of_mem (f:=RawSeparate.sepF)
    (List.mem_append_right schemaTables (.tail _ (.tail _ List.mem_cons_self))))

theorem memberPaid :
    RawSeparate.sepF Prepared.Comparison.Root.member ∈ adjoinF :: extra ps :=
  .tail _ (List.mem_map_of_mem (f:=RawSeparate.sepF)
    (List.mem_append_right schemaTables (.tail _ (.tail _ (.tail _ List.mem_cons_self)))))

theorem verified : Prepared.Tag.Scheme.Rules rankF (adjoinF :: extra ps) :=
  Prepared.Tag.Scheme.allRules Prepared.Tag.atRank List.mem_cons_self termPaid sepPaid collPaid

theorem scheme (checks : Prepared.Tag.Scheme.Rules rankF (adjoinF :: extra ps)) :
    Prepared.Tag.SchemeRead rankF (adjoinF :: extra ps) := by
  have p : ∀ F ∈ schemaTables, RawSeparate.sepF F ∈ adjoinF :: extra ps :=
    fun F h => .tail _ (List.mem_map_of_mem (f:=RawSeparate.sepF) (List.mem_append_left _ h))
  intro n Γ s f σ
  exact Prepared.Tag.Scheme.finish checks.checks (p _ (.tail _ List.mem_cons_self))
    (p _ (.tail _ (.tail _ List.mem_cons_self))) (p _ List.mem_cons_self)

theorem guard : Prepared.Comparison.Root.Guarded (decoder ps) rankF :=
  Prepared.Comparison.Root.guardValid (List.mem_append_left _ List.mem_cons_self)

open Prepared.Comparison.Root
open Row.Rejection.Probe.Logic.Finite (multipleTest productTest)

/-- The evaluation laws must use the very table inhabited by the
singleton and by the simultaneous scan. -/
def Positive (ps : List (HF.Formula 5)) : Prop :=
  ∃ rest : HF.Formula 1, depth rest ≤ 975 ∧
    (∀ {n} {Γ : List (HF.Formula n)} {s : Fin 6 → Fin n},
      Prepared.Tag.Supplied Γ rankF s (adjoinF :: extra ps) →
        HeadLaw Γ (Proof.combined rest)) ∧
    ScanTables (adjoinF :: extra ps) rankF (Proof.combined rest) ∧
    Proof.CoreChecks (Proof.combined rest)

theorem positive (checks : Positive ps) : Verification (decoder ps) rankF := by
  obtain ⟨rest,size,single,tables,rows⟩ := checks
  refine Proof.verifiedRows size ?_ rows
  have inc : ∀ p ∈ adjoinF :: extra ps, closedAtInput p ∈ decoder ps := by
    intro p h
    rcases List.mem_cons.mp h with rfl|h
    · exact List.mem_append_left _ List.mem_cons_self
    exact closesPaid p h
  have ready : ∀ p ∈ schemaTables, RawSeparate.sepF p ∈ adjoinF :: extra ps :=
    fun _ h => .tail _ (List.mem_map_of_mem (f:=RawSeparate.sepF) (List.mem_append_left _ h))
  intro n Γ ρ x z p u a ν i
  exact prepareOfTables (Proof.combinedSize size) inc List.mem_cons_self
    (ready multipleTest (.tail _ List.mem_cons_self))
    (ready productTest (.tail _ (.tail _ List.mem_cons_self))) memberPaid single tables i

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Funded
end
