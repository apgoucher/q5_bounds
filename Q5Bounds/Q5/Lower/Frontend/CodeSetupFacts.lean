import Q5Bounds.Q5.Lower.Frontend.CodeMeet
import Q5Bounds.Q5.Lower.Frontend.CodeUnionSeparation
import Q5Bounds.Q5.Lower.Frontend.CodeUnionCollection
import Q5Bounds.Q5.Lower.Frontend.CodeVerifierEnd
import Q5Bounds.Q5.Lower.Frontend.CodeComposeFinish
import Q5Bounds.Q5.Lower.Frontend.CodeRecognizeLogical
import Q5Bounds.Q5.Lower.Frontend.CodeNumberSetup
import Q5Bounds.Q5.Lower.Frontend.CodeNumeralDecision
import Q5Bounds.Q5.Lower.Frontend.CodeFamilyChoose
import Q5Bounds.Q5.Lower.Frontend.CodeSetupReflection
import Q5Bounds.Q5.Lower.Frontend.CodeSearchTyped

/-! # Set constructions and inductions paid for at the verifier input -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof
open Q5Bounds.Q5.Lower
open LaverWA0
variable {Ω : List (HF.Formula 1)}

def checkTheory (Ω : List (HF.Formula 1)) :=
  withNumbers (Decide.CheckUnique.augment (withCheckSeparation Ω))

theorem Background.checks (h : Background Ω) : Background (checkTheory Ω) :=
  (Decide.CheckUnique.insert h.withCheckSeparation).withNumbers

def orderTheory (Ω : List (HF.Formula 1)) :=
  Order.Compose.augment (closedAtInput Order.Compose.intersection ::
    withFilter (closedAtInput Decide.Numericity.ax :: checkTheory Ω))

theorem Background.order (h : Background Ω) : Background (orderTheory Ω) :=
  Order.Compose.augmentBackground (RawMeet.addIntersection (Decide.Numericity.insert h.checks).withFilter)

def setupTheory (Ω : List (HF.Formula 1)) := verifierTheory (orderTheory Ω)

theorem Background.setup (h : Background Ω) : Background (setupTheory Ω) := h.order.verifier

theorem orderKept {p : HF.Formula 1} (h : p ∈ orderTheory Ω) : p ∈ setupTheory Ω :=
  inputKept (.tail _ (.tail _ (.tail _ (.tail _ h))))

theorem orderInputs (Ω : List (HF.Formula 1)) : Order.Compose.Inputs (setupTheory Ω) :=
  ⟨inputEquality _, orderKept (.tail _ (.tail _ List.mem_cons_self)),
    orderKept (.tail _ List.mem_cons_self), orderKept List.mem_cons_self⟩

theorem unionAtInput (Ω : List (HF.Formula 1)) :
    closedAtInput (PureZFCore.sentence .union) ∈ setupTheory Ω :=
  orderKept (.tail _ (.tail _ (.tail _ (filterUnion _))))

theorem inductionKept {p : HF.Formula 1} (h : p ∈ closedAtInput Decide.Numericity.ax :: checkTheory Ω) :
    p ∈ setupTheory Ω :=
  orderKept (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ h)))))

theorem setupKept {p : HF.Formula 1} (h : p ∈ Ω) : p ∈ setupTheory Ω :=
  inductionKept (.tail _ (numbersKept (.tail _ (.tail _ (checkSeparationKept h)))))

open Atoms.Equation in
theorem graphInputs (i : Instances Ω) :
    GraphInputs (setupTheory Ω) :=
  ⟨⟨setupKept i.inner,setupKept i.middle,setupKept i.outer⟩,unionAtInput Ω,
    orderKept (.tail _ (.tail _ (.tail _ (filterInput _))))⟩

theorem setupOrder (Ω : List (HF.Formula 1)) : Order.StepComposition (setupTheory Ω) :=
  Order.Compose.derive (orderInputs Ω)

/-- The decision procedure can use this site before its own proof is installed. -/
theorem setupSite (i : Atoms.Equation.Instances Ω) :
    SiteInfo (setupTheory Ω) :=
  (graphInputs i).site (setupOrder Ω) (Foundation.Chain.allInputs _)
    (inputKept (.tail _ (.tail _ (.tail _ List.mem_cons_self))))

open CodeInduction
open Force (Pf progressSite)

open Decide Decide.Numericity

private theorem setupClosed (Ω : List (HF.Formula 1)) :
    Atoms.Equation.Closed (atSite (setupTheory Ω)) (setupTheory Ω) :=
  fun _ h => .tail _ (Order.Compose.source (k:=11) h)

open Atoms.Equation Decide.NumberCases in
private theorem setupSeparate (Ω : List (HF.Formula 1)) :
    Separate (atSite (setupTheory Ω)) := by
  have hs : closedAtInput NumberSetup.separation ∈ setupTheory Ω :=
    inductionKept (.tail _ (numberSeparation _))
  intro m Δ f i X s
  exact fiveAt (p:=VonNeumannArithmetic.ex (cutSet (1 : Fin 6) 2 0))
    ((setupClosed Ω).map i) hs (by decide +kernel) X s s s s

theorem setupSeparation (Ω : List (HF.Formula 1)) :
    CheckSeparation.Inputs (setupTheory Ω) :=
  (checkSeparationInputs Ω).lift fun h =>
    inductionKept (.tail _ (numbersKept (.tail _ (.tail _ h))))

theorem setupExt (Ω : List (HF.Formula 1)) :
    closedAtInput (PureZFCore.sentence .extensionality) ∈ setupTheory Ω :=
  inductionKept (.tail _ (numbersKept (.tail _ List.mem_cons_self)))

theorem setupUnique (Ω : List (HF.Formula 1)) :
    CheckUnique.Small (atSite (setupTheory Ω)) :=
  CheckUnique.deriveAt (orderInputs Ω).equality (setupExt Ω)
    (inductionKept (.tail _ (numbersKept List.mem_cons_self)))

theorem setupGround (Ω : List (HF.Formula 1)) :
    GroundNaturals (atSite (setupTheory Ω)) := by
  have seed : closedAtInput NumberSetup.seed ∈ setupTheory Ω :=
    inductionKept (.tail _ (numberSeed _))
  exact ⟨((orderInputs Ω).equality.atBase 11).push _,
    .tail _ (Order.Compose.source (k:=11) (setupExt Ω)),
    Force.get (.tail _ (Order.Compose.source (k:=11) seed))⟩

private theorem setupLaws (Ω : List (HF.Formula 1)) :
    Family.Laws (atSite (setupTheory Ω)) := by
  let T := setupTheory Ω
  have g := setupGround Ω
  have h : CheckUnique.Step (atSite T) := by
    intro m Δ f i a y z old u v
    exact CheckUnique.advance (g.eq.map i) (Force.get (g.map i).ext) old u v
  have law : closedAtInput CheckUnique.ax ∈ T :=
    inductionKept (.tail _ (numbersKept List.mem_cons_self))
  have c := setupClosed Ω
  exact ⟨g,setupSeparate Ω,c _ (inputPairing _),c _ (unionAtInput Ω),
    CheckUnique.run h (c _ law)⟩

/-- The name of the number set and its entire checking graph are constructed
    in the given order site. No external enumeration of the numbers is used. -/
theorem setupFamily (Ω : List (HF.Formula 1)) :
    Pf (Atoms.context (setupTheory Ω)) family Force.T := by
  have i : Force.extend Atoms.old (atSite (setupTheory Ω)) (Atoms.context (setupTheory Ω)) :=
    fun _ b => List.mem_map_of_mem b
  apply FamilySite.build (orderInputs Ω)
  intro m Δ f j W κ L t M data
  have l := Force.comp i j
  exact Family.choose f ((setupLaws Ω).map l) data (setupSeparation Ω) ((setupClosed Ω).map l)

/-- A single family deduction supplies the four check laws as well as
    both clauses of the decision procedure. -/
theorem setupChecks (i : Atoms.Equation.Instances Ω)
    (F : Pf (Atoms.context (setupTheory Ω)) family Force.T) :
    CheckRules (atSite (setupTheory Ω)) progressSite := by
  have g := setupGround Ω
  have pair : Order.pairLaw 12 ∈ atSite (setupTheory Ω) :=
    .tail _ (Order.Compose.source (k:=11) (inputPairing _))
  have z := NumberCases.obtainZero g.seed
  have u : CheckUnique.Small (atSite (setupTheory Ω)) := setupUnique Ω
  exact ⟨g.eq,(setupSite i).data,liveOfFamily F (orderInputs Ω) pair z u,totalOfFamily F,
    Decide.realise _ g.eq pair z u,CheckUnique.Small.unique u⟩

theorem setupNumbers (r : CheckRules (atSite (setupTheory Ω)) progressSite) :
    Facts (atSite (setupTheory Ω)) progressSite :=
  ⟨r.data,NameClosure.atSite (orderInputs Ω),r.cases
    (fromGround r.eq (setupSeparate Ω) (setupGround Ω).seed),
    .tail _ (Order.Compose.source (k:=11) (inductionKept List.mem_cons_self))⟩

theorem setupDecision (a : SiteInfo (setupTheory Ω))
    (F : Pf (Atoms.context (setupTheory Ω)) family Force.T)
    (r : CheckRules (atSite (setupTheory Ω)) progressSite) :
    Force.DecisionInput (setupTheory Ω) := by
  let T := setupTheory Ω
  have i : Force.extend Atoms.old (atSite T) (Atoms.context T) :=
    fun _ b => List.mem_map_of_mem b
  have j : Force.extend (Prepared.shiftSlots 16 2) (Atoms.context T) (scope T) :=
    fun _ b => .tail _ (List.mem_map_of_mem b)
  obtain ⟨n,h⟩ := familyFields T
  have s : FamilyRules (scope T) site 0 1 :=
    ⟨((setupGround Ω).map i).map j,(r.map i).map j,n,h⟩
  exact Decide.decisionInput a (Force.pad F (by decide))
    (Decide.decoder (inputEquality _) s.checks.live) s.zero s.step

/-- The witnesses and inner deductions for the chosen site. The numerical
    input is supplied separately by ground induction on the check names. -/
structure SitePlan (Ω : List (HF.Formula 1)) where
  Δ : List (HF.Formula 1)
  G : HF.Formula 1
  R : HF.Formula 6
  stages : Prepared.Stages Δ G
  small : GraphKit.depth R ≤ 2^252
  choose : Pf (Line.acceptable :: Ω) (Prepared.chosen R) (2^253-2048)
  depth : ∀ u ∈ Δ, GraphKit.depth u ≤ 2^246
  facts : ∀ u ∈ Δ, Pf (Prepared.localAt Ω R)
    (Force.tr Prepared.location 0 Prepared.checkSlots u) Force.floorHeight

theorem SitePlan.build (p : SitePlan Ω) (negative : Search.reflectF MatrixEval.reject ∈ Ω)
    (numbers : Decide.Numericity.Facts (atSite Ω) progressSite) : SiteConstruction Ω :=
  ⟨p.Δ,p.G,p.R,p.stages,p.small,p.choose,p.depth,negative,numbers.atInput p.small,p.facts⟩

/-- Ground deductions left after constructing the order and
    the equality graph. The decision argument
    takes place after the checked family of all ground numbers is opened. -/
structure SetupProofs (Ω : List (HF.Formula 1)) (Ξ : List (HF.Formula 5)) : Prop where
  initial : Nonempty (SitePlan (setupTheory Ω))
  row : Row.Shared Ξ
  depth : ∀ u ∈ Ξ, GraphKit.depth u ≤ 2^246
  facts : ∀ u ∈ Ξ, Pf (common ++ raised (setupTheory Ω))
    (Force.tr progressSite 0 Force.progressSlots u) (2^253)
  equations : Search.Reflection.Equations (atSite (setupTheory Ω)) progressSite

/-- To construct the last field of SetupProofs it suffices to type a
    term's output in both interpretations and compare the five symbols.
    The decision and coverage proofs come from the common site. -/
theorem setupEquations
    (typed : Search.Reflection.TypedTerms (atSite (setupTheory (withCollection Ω))) progressSite)
    (symbols : Search.Reflection.SymbolTests (atSite (setupTheory (withCollection Ω))) progressSite) :
    Search.Reflection.Equations (atSite (setupTheory (withCollection Ω))) progressSite := by
  have a := setupSite (collectionInputs Ω)
  have F := setupFamily (withCollection Ω)
  have checks := setupChecks (collectionInputs Ω) F
  have numbers := setupNumbers checks
  intro B r s x y
  exact typed.equations ⟨a.data.order,a.data.congruence,
    Force.DecisionInput.expand (setupDecision a F checks),
    numbers.coverage checks.total checks.live⟩ a.order symbols s x y

theorem SetupProofs.three {Ξ : List (HF.Formula 5)} (s : SetupProofs (withCollection Ω) Ξ) :
    Three (setupTheory (withCollection Ω)) := by
  have a := setupSite (collectionInputs Ω)
  have g : InductionInputs (setupTheory (withCollection Ω)) := Foundation.Chain.allInputs _
  obtain ⟨p⟩ := s.initial
  have F := setupFamily (withCollection Ω)
  have checks := setupChecks (collectionInputs Ω) F
  have numbers := setupNumbers checks
  have tests : Search.Reflection.Inputs (setupTheory (withCollection Ω)) :=
    ⟨a,setupDecision a F checks,numbers.coverage checks.total checks.live,s.equations⟩
  have seed := tests.initial p.stages p.small p.choose p.depth (numbers.atInput p.small) p.facts
  exact ⟨a.setup seed g.verifier,
    a.progress (Row.ofShared s.row) s.depth s.facts, tests.output⟩

end Q5Bounds.Frontend.SetProof
end
