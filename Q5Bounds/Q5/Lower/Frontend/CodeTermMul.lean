import Q5Bounds.Q5.Lower.Frontend.CodeTermMulCases

/-! # Guarded induction for multiplication at numeral names

Use the closed addition sentence as a temporary hypothesis in the induction.
Discharge it with the addition proof before its final height enlargement. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GroundMatrix.Terms.Multiplication
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open CodeInduction CodeInduction.ForcedFinish
open Source.Forcing.Realize.Critical
open RawAccessibleNames (guard)
open RawEventualHeredity (nameEquality)
open Root (Num zero succ plus times)
open RawEventualStage (numeralLaw)
open Translation
open private Numeric.shift from Q5Bounds.Q5.Lower.Frontend.CodeAll
open Q5Bounds.Frontend.Proof hiding budget
open private Root.Eqn Root.sym
  from Q5Bounds.Q5.Lower.Frontend.CodeArithmetic
open private Root.hasPred Root.predecessor from Q5Bounds.Q5.Lower.Frontend.CodeComponent
open Addition (One Two first second param pivot cap D Good Fact liftFact
  fresh low openedPrior rankLimit heightLimit)
open private lawAtInit from Q5Bounds.Q5.Lower.Frontend.CodeTermMulCases
open private Addition.choose Addition.byIndex Addition.assemble Addition.price
  from Q5Bounds.Q5.Lower.Frontend.CodeTermAdd
open Line.CheckChild (assume)

theorem split (h : Laws) : Deduction scope predAt rankLimit rankLimit := by
  let c := Formula.equal pivot (succ Addition.last)
  have r : formulaRank predAt ≤ 900 := graphRank .mul ..
  have a : Deduction before predAt cap (cap+52) := by
    apply (Deduction.exE (b:=c) (q:=predAt) (Deduction.hyp .here) (nextCase h.advance)).enlarge
    · have l := low
      have rc : formulaRank c = 0 := rfl
      omega
    · omega
  exact Addition.choose r rfl rfl (Root.predecessor (Γ:=scope) .here) (zeroCase h.seed) a

abbrev doubleScope := guard (name (F:=Two) .here) :: liftHyps .num init
abbrev tripleScope := guard (name (F:=Addition.Three) .here) :: liftHyps .num doubleScope
abbrev result := times param pivot
abbrev canonical := product param pivot result
abbrev candidate := product param pivot Addition.last
abbrev eqn : Form Addition.Three := .equal Addition.last result

private theorem atIndex (h : Laws) :
    Deduction doubleScope predAt heightLimit heightLimit :=
  Addition.byIndex (graphRank .mul first second (nu (times first second)))
    lawAtInit (by decide +kernel) (split h)

theorem canonicalGraph (h : Laws) :
    Deduction tripleScope canonical heightLimit (heightLimit+2) := by
  have t := (atIndex h).lift .num
  rw [predAt,productLift] at t
  exact t.weaken _

private def lastLaw : Ref tripleScope (numeralLaw Addition.Three) :=
  .there (Numeric.shift .num (.there (Numeric.shift .num lawAtInit)))

private theorem functional (h : Laws) :
    D (candidate::canonical::tripleScope) (nameEquality (nu Addition.last) (nu result)) (cap+42) := by
  have a : Fact init uniqueF (cap+3) := (liftFact (h.unique.weaken _)).weaken _
  have b : Fact doubleScope uniqueF (cap+5) := (liftFact a).weaken _
  have c : Fact tripleScope uniqueF (cap+7) := (liftFact b).weaken _
  have f := Guards.mul lastLaw param pivot
  have g : Good tripleScope (nu result) 1000 := by
    have lo := low
    have m : tripleScope.length ≤ 100 := by decide +kernel
    apply ((f.mp (.hyp (.there (.there .here)))).mp (.hyp (.there .here))).enlarge <;> omega
  have l := low
  have u : Fact (candidate::canonical::tripleScope) uniqueF (cap+32) :=
    ((c.weaken _).weaken _).enlarge le_rfl (by omega)
  apply getUnique u param pivot Addition.last result
  · exact assume (.there (.there (.there (.there .here))))
  · exact assume (.there (.there (.there .here)))
  · exact assume (.there (.there .here))
  · exact ((g.weaken _).weaken _).enlarge le_rfl (by omega)
  · exact assume .here
  · exact assume (.there .here)

private theorem reflected (h : Laws) :
    D (candidate::canonical::tripleScope) eqn (cap+43) := by
  have q := ((Reflection.carry .num ((Reflection.carry .num
    ((Reflection.carry .num (Reflection.atStart.weaken (statement .add base))).weaken (guard (name .here)))).weaken
    (guard (name .here)))).weaken (guard (name .here)))
  have z := Reflection.applyAt ((q.weaken canonical).weaken candidate) (by decide) Addition.last result
  have l := low
  have m : tripleScope.length ≤ 100 := by decide +kernel
  have b : Good tripleScope (nu result) 1000 := by
    have f := Guards.mul lastLaw param pivot
    apply ((f.mp (.hyp (.there (.there .here)))).mp (.hyp (.there .here))).enlarge <;> omega
  apply (((z.mp (.hyp (.there (.there .here)))).mp ((b.weaken _).weaken _)).mp
    (functional h)).enlarge <;> omega

private theorem reverse :
    D (eqn::canonical::tripleScope) candidate 5 := by
  have e : Root.Eqn (eqn::canonical::tripleScope) Addition.last result 0 :=
    (Deduction.hyp .here).enlarge (by decide) le_rfl
  have p : D (eqn::canonical::tripleScope) canonical 0 := assume (.there .here)
  exact (output (Root.sym e) p (by decide)).enlarge le_rfl (by decide)

abbrev both := (candidate.imp eqn).conj (eqn.imp candidate)

theorem atTriple (h : Laws) :
    Deduction tripleScope both heightLimit (heightLimit+8) := by
  have a : formulaRank candidate ≤ 900 := graphRank .mul ..
  have b : formulaRank canonical ≤ 900 := graphRank .mul ..
  have c : formulaRank eqn = 0 := rfl
  exact Addition.assemble b a c (canonicalGraph h) (reflected h) reverse

private abbrev guarded (Δ : Assumptions base) : Assumptions Addition.Three :=
  guard (name .here) :: liftHyps .num
    (guard (name .here) :: liftHyps .num (guard (name .here) :: liftHyps .num Δ))

private theorem closeAt {Δ : Assumptions base} {P : Form Addition.Three} (r : formulaRank P ≤ 1024)
    (body : Deduction (guarded Δ) P heightLimit (heightLimit+8)) :
    Deduction Δ ((((guard (nu param)).imp ((guard (nu pivot)).imp
      ((guard (nu Addition.last)).imp P))).forallFreeTop Kind.num).forallFreeTop Kind.num
        |>.forallFreeTop Kind.num) heightLimit (heightLimit+14) := by
  have l : 10000 ≤ heightLimit := by decide
  apply body.intro.intro.intro.allI.allI.allI.enlarge _ le_rfl
  simp only [formulaRank,rank_guard,formulaRank_all,formulaRank_weaken]
  omega

theorem withAddition (h : Laws) :
    Deduction withSum (statement .mul base) heightLimit (heightLimit+14) := by
  have r : formulaRank candidate ≤ 900 := graphRank .mul ..
  have c : formulaRank eqn = 0 := rfl
  have p : formulaRank both ≤ 1024 := Addition.price r c
  exact closeAt (Δ:=withSum) p (atTriple h)

/-- Retain the original price of the six introductions for addition. -/
theorem tightAddition (h : Addition.Laws) :
    Deduction start (statement .add base) heightLimit (heightLimit+14) := by
  have r : formulaRank Addition.candidate ≤ 900 := graphRank .add ..
  have c : formulaRank Addition.eqn = 0 := rfl
  have p : formulaRank Addition.both ≤ 1024 := Addition.price r c
  exact closeAt (Δ:=start) p (Addition.atTriple h)

private theorem compose {A M : Form base} (ra : formulaRank A ≤ 2048)
    (rm : formulaRank M ≤ 2048) (a : Deduction start A heightLimit (heightLimit+14))
    (m : Deduction (A::start) M heightLimit (heightLimit+14)) :
    Deduction start M heightLimit (heightLimit+16) := by
  apply (a.cut m).enlarge
  · have l : 4096 ≤ heightLimit := by decide
    simp only [formulaRank]; omega
  · omega

theorem tightProduct (a : Addition.Laws) (m : Laws) :
    Deduction start (statement .mul base) heightLimit (heightLimit+16) :=
  compose (statementRank .add base) (statementRank .mul base) (tightAddition a) (withAddition m)

theorem closed (a : Addition.Laws) (m : Laws) : Closed .mul :=
  (tightProduct a m).enlarge (by decide) (by decide)

theorem convert (a : Addition.Laws) (m : Laws) : TermConversion :=
  fromClosed (Addition.closed a) (closed a m)

theorem calibration (a : Addition.Laws) (m : Laws) : Calibration :=
  calibrateClosed (Addition.closed a) (closed a m)

end Q5Bounds.Frontend.SetProof.GroundMatrix.Terms.Multiplication
end
