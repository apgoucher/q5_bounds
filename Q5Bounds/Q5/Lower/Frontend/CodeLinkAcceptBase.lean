import Q5Bounds.Q5.Lower.Frontend.CodeLinkAccept

/-! # Membership of the input in an arbitrary inductive set

Use guarded induction with the inductive set as a fixed raw parameter.
The step receives every smaller numeral's membership in this same set. -/
noncomputable section
namespace Q5Bounds.Frontend.CodeInduction.ForcedFinish.Link.Accept
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open RawAccessibleNames (guard)
open RawEventualStage (numeralLaw)
open Source.Forcing.Realize.Critical.CodeChecks (opened)
open private LaverWA0.VonNeumannArithmetic.inductiveSet from Q5Bounds.Theory.VonNeumannArithmetic
open private Numeric.shift from Q5Bounds.Q5.Lower.Frontend.CodeAll
open private Line.Gen.close from Q5Bounds.Q5.Lower.Frontend.CodeLineGen
open private Line.Ground.readAll from Q5Bounds.Q5.Lower.Frontend.CodeForceImpIntro

def classScope := bind start (Line.read (LaverWA0.VonNeumannArithmetic.inductiveSet 0) (push v))

def belongs : Numeric.Pred (.raw :: base) :=
  Line.read (.mem 0 1) (SetArithmetic.two (name .here) (.fvar (.there .here)))

def inductionScope := Numeric.hypotheses classScope belongs

def law : Ref start (numeralLaw base) := by
  let f : Ref opened (numeralLaw _) :=
    .there (.there (.there (.there (.there (.there (.there (.there (.there (.there .here)))))))))
  exact .there (Numeric.shift .num (Numeric.shift .num f))

def valid : Ref start (guard (name input)) := by
  let g : Ref opened (guard (name .here)) :=
    .there (.there (.there (.there (.there (.there (.there (.there .here)))))))
  exact .there (Numeric.shift .num (Numeric.shift .num g))

private theorem memberRank : formulaRank belongs ≤ 64 :=
  (Line.read_rank _ _).trans (by decide)

private theorem atInput (step : Deduction inductionScope belongs 65536 65536) :
    Deduction classScope
      (Line.read (.mem 1 0) (push v)) 67000 67000 := by
  have N : Ref classScope (numeralLaw _) := .there (.there (Numeric.shift .raw law))
  have G : Ref classScope (guard (name (.there input))) :=
    .there (.there (Numeric.shift .raw valid))
  have h := Numeric.allIndices (P:=belongs) (memberRank.trans (by decide)) N step
  have u := Deduction.allE (b:=(guard (name .here)).imp belongs) h (number (.there input))
  have hit := Deduction.mp (p:=guard (name (.there input)))
    (q:=Line.read (.mem 1 0) (push v)) u (Deduction.hyp G)
  apply hit.enlarge
  · have r := memberRank
    simp only [formulaRank,rank_guard,List.length_cons]
    have l : base.length ≤ 100 := by decide
    omega
  · have e : classScope.length ≤ 100 := of_decide_eq_true rfl
    have l : (Kind.raw :: base).length ≤ 100 := by decide
    omega

theorem numberAtInput (step : Deduction inductionScope belongs 65536 65536) :
    Deduction start natural (2^254) (2^254) := by
  have r : formulaRank natural ≤ 67000 := (Line.read_rank _ _).trans (by decide +kernel)
  have e : natural = Line.Gen.every (Line.read (LaverWA0.VonNeumannArithmetic.inductiveSet 0) (push v))
      (Line.read (.mem 1 0) (push v)) := by
    rw [natural,VonNeumannArithmetic.number,Line.Ground.readAll]
    rfl
  rw [e] at r ⊢
  exact (Line.Gen.close r (atInput step)).enlarge (by decide) (by decide)

end Q5Bounds.Frontend.CodeInduction.ForcedFinish.Link.Accept
end
