import Q5Bounds.Q5.Lower.Frontend.CodeTermNative

/-! # PA equations and the two guarded numerical induction cases for addition -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GroundMatrix.Terms.Addition
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open CodeInduction CodeInduction.ForcedFinish
open Source.Forcing.Realize.Critical
open RawAccessibleNames (guard)
open RawEventualHeredity (nameEquality)
open RawMemberRepresentative (quotientMember)
open Item1SchemaChallenge (sig)
open Item1IntrinsicQuantified (N)
open Root (Num zero succ plus times)
open MatrixEval (Arg)
open SetArithmetic (Slots two three)
open RawEventualStage (numeralLaw)
open GraphKit (depth depth_ex depth_and depth_rename)
open VonNeumannArithmetic (ex andF)
open Translation
open private Numeric.shift from Q5Bounds.Q5.Lower.Frontend.CodeAll
open Line.Ground (old)
open Link.Accept.Rep (erank qrank)
open Q5Bounds.Frontend.Proof hiding budget
open private LaverWA0.SetArithmetic.Slots.up from Q5Bounds.Theory.Arithmetic
open private Line.Ground.readAll from Q5Bounds.Q5.Lower.Frontend.CodeForceImpIntro
open private Line.Gen.wk Line.Gen.wkTerm Line.Gen.wkGuard from Q5Bounds.Q5.Lower.Frontend.CodeLineGen
variable {F : Ctx} {Γ : Assumptions F} {d e n : Nat} {B : SortContext sig}
variable {k : Nat} {x y u v : Raw F}

open private Root.Eqn Root.sym Root.liftRight Root.addZero Root.addSucc
  from Q5Bounds.Q5.Lower.Frontend.CodeArithmetic
open private Q5Bounds.Frontend.SetProof.GroundMatrix.Terms.mapStep
  from Q5Bounds.Q5.Lower.Frontend.CodeTermInitial
open Line.CheckChild (assume)

private theorem naturalFirst : D init (Positive.natural (name .here)) 67025 := by
  let p : Form One := (guard (name .here)).imp (Positive.natural (name .here))
  have e : formulaRank (Positive.natural (name (F:=One) .here)) ≤ 16384 :=
    (Line.read_rank _ _).trans (by decide +kernel)
  have u : D start (p.forallFreeTop Kind.num) 67021 :=
    Guards.naturalAtStart.enlarge (by decide) le_rfl
  have rp : formulaRank p ≤ 90000 := by simp only [p,formulaRank,rank_guard]; omega
  have t := fresh u rp
  exact ((t.weaken _).mp (.hyp .here)).enlarge (by simp) le_rfl

theorem initialGraph (law : Fact start seedF cap) :
    D atZero (sum first zero first) (cap+38) := by
  have s : Fact atZero seedF (cap+32) :=
    ((((liftFact ((liftFact law).weaken _)).weaken _).weaken _).weaken _).enlarge le_rfl (by omega)
  have n : Ref atZero (numeralLaw Two) := .there (.there (.there
    (Numeric.shift .num (.there (Numeric.shift .num Link.Accept.law)))))
  have p := naturalFirst.lift .num
  unfold Positive.natural at p
  rw [shiftRead] at p
  have l := low
  have m : atZero.length ≤ 100 := by decide +kernel
  exact getSeed s first (assume (.there (.there (.there .here))))
    ((zeroGuard n).enlarge (by omega) (by omega))
    ((((p.weaken _).weaken _).weaken _).enlarge le_rfl (by omega))
    ((Link.Accept.emptyNumeral n m).enlarge (by omega) (by omega))

theorem zeroCase (law : Fact start seedF cap) : D atZero predAt (cap+41) := by
  have e : Root.Eqn atZero second zero 0 := (Deduction.hyp .here).enlarge (by decide) le_rfl
  have s := output (Root.sym (Root.addZero first)) (initialGraph law) (by decide)
  have u := input (Root.sym e) s (by decide)
  have f := Root.sym (Root.liftRight first e)
  exact (output f u (by decide)).enlarge le_rfl (by omega)

def nextLaw : Ref atNext (numeralLaw Three) :=
  .there (Numeric.shift .num (.there (.there (.there
    (Numeric.shift .num (.there (Numeric.shift .num Link.Accept.law)))))))

private theorem stepGraph (r : Num Three) :
    D atNext (successor (nu r) (nu (succ r))) (cap+32) := by
  have a := Link.Accept.successorNumeral .here (Numeric.shift .num nextLaw) (by decide +kernel)
  have t : D atNext (stepLaw Three) 8193 := by
    apply a.allI.enlarge _ le_rfl
    have b := Line.read_rank S.succ (two (name (F:=.num::Three) .here) (nu (succ (number .here))))
    have c := succDepth
    have d := low
    change max 8192 (formulaRank (Line.read S.succ (two (name (F:=.num::Three) .here)
      (nu (succ (number .here)))))+2) ≤ cap
    omega
  unfold stepLaw at t
  rw [← show inst (successor (name (F:=.num::Three) .here) (nu (succ (number .here))))
      (VariableSubstitution.instantiateFreeTop r) = successor (nu r) (nu (succ r)) from
    Q5Bounds.Frontend.SetProof.GroundMatrix.Terms.mapStep (VariableSubstitution.instantiateFreeTop r)]
  apply (t.allE r).enlarge
  · have b := Line.read_rank S.succ (two (name (F:=.num::Three) .here) (nu (succ (number .here))))
    have c := succDepth
    have d := low
    unfold successor
    omega
  · have d := low; omega

theorem advancedGraph (law : Fact start advanceF cap) :
    D atNext (sum param (succ last) (succ (plus param last))) (cap+45) := by
  have u : Fact scope advanceF (cap+5) :=
    ((liftFact ((liftFact law).weaken _)).weaken _).weaken _
  have f : Fact atNext advanceF (cap+32) :=
    ((liftFact (u.weaken _)).weaken _).enlarge le_rfl (by omega)
  have l := low
  have m : atNext.length ≤ 100 := by decide +kernel
  have a : Good atNext (nu param) 0 := assume (.there (.there (.there (.there .here))))
  have b : Good atNext (nu pivot) 0 := assume (.there (.there (.there .here)))
  have c : Good atNext (nu last) 400 := by
    apply (((Guards.down nextLaw last pivot).mp b).mp smaller).enlarge <;> omega
  have d : Good atNext (nu (plus param last)) 1000 := by
    apply (((Guards.add nextLaw param last).mp a).mp c).enlarge <;> omega
  exact getAdvance f param last (plus param last)
    (a.enlarge le_rfl (by omega)) (c.enlarge le_rfl (by omega))
    (d.enlarge le_rfl (by omega))
    (((Guards.successor nextLaw last).mp c).enlarge (by omega) (by omega))
    (((Guards.successor nextLaw (plus param last)).mp d).enlarge (by omega) (by omega))
    (stepGraph _) (stepGraph _) (prior.enlarge le_rfl (by omega))

theorem nextCase (law : Fact start advanceF cap) :
    D atNext (predAt.weakenFree Kind.num) (cap+48) := by
  have e : Root.Eqn atNext pivot (succ last) 0 := (Deduction.hyp .here).enlarge (by decide) le_rfl
  have s := output (Root.sym (Root.addSucc param last)) (advancedGraph law) (by decide)
  have u := input (Root.sym e) s (by decide)
  have f := Root.sym (Root.liftRight param e)
  rw [predAt,sumLift]
  exact (output f u (by decide)).enlarge le_rfl (by omega)

end Q5Bounds.Frontend.SetProof.GroundMatrix.Terms.Addition
end
