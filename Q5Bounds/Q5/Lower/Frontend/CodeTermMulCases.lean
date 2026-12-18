import Q5Bounds.Q5.Lower.Frontend.CodeTermMulNative

/-! # Zero and successor cases for multiplication under the closed addition law -/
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
open private Line.Gen.wk Line.Gen.wkTerm Line.Gen.wkGuard from Q5Bounds.Q5.Lower.Frontend.CodeLineGen
variable {F : Ctx} {Γ : Assumptions F} {d e : Nat}
variable {k : Nat}

open private Root.Eqn Root.sym Root.mulZero Root.mulSucc Root.mulRight
  from Q5Bounds.Q5.Lower.Frontend.CodeArithmetic
open private Root.hasPred Root.predecessor from Q5Bounds.Q5.Lower.Frontend.CodeComponent
open Addition (One Two first second param pivot cap D Good Fact liftFact
  fresh low openedPrior rankLimit heightLimit)
open Line.CheckChild (assume)

private def shiftAdd (h : Ref Γ (statement .add F)) :
    Ref (liftHyps .num Γ) (statement .add (.num::F)) := by
  have q := Numeric.shift .num h
  rw [Line.Gen.wk,substStatement] at q
  exact q

private def addAtNext : Ref atNext (statement .add Addition.Three) := by
  have a : Ref init (statement .add One) := .there (shiftAdd .here)
  have b : Ref before (statement .add Two) := .there (.there (.there (shiftAdd a)))
  exact .there (shiftAdd b)

private def lawAtInit : Ref init (numeralLaw One) :=
  .there (Numeric.shift .num (.there Link.Accept.law))

private theorem naturalFirst : D init (Positive.natural (name .here)) 67026 := by
  let p : Form One := (guard (name .here)).imp (Positive.natural (name .here))
  have e : formulaRank (Positive.natural (name (F:=One) .here)) ≤ 16384 :=
    (Line.read_rank _ _).trans (by decide +kernel)
  have u : D withSum (p.forallFreeTop Kind.num) 67022 :=
    (Guards.naturalAtStart.weaken _).enlarge (by decide) le_rfl
  have rp : formulaRank p ≤ 90000 := by simp only [p,formulaRank,rank_guard]; omega
  have t := Addition.fresh u rp
  exact ((t.weaken _).mp (.hyp .here)).enlarge (by simp) le_rfl

theorem initialGraph (law : Fact start seedF cap) :
    D atZero (product first zero zero) (cap+38) := by
  have s : Fact atZero seedF (cap+32) :=
    ((((liftFact ((liftFact (law.weaken _)).weaken _)).weaken _).weaken _).weaken _).enlarge le_rfl (by omega)
  have n : Ref atZero (numeralLaw Two) := .there (.there (.there
    (Numeric.shift .num lawAtInit)))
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
  have s := output (Root.sym (Root.mulZero first)) (initialGraph law) (by decide)
  have u := input (Root.sym e) s (by decide)
  have f := Root.sym (Root.mulRight first e)
  exact (output f u (by decide)).enlarge le_rfl (by omega)

def nextLaw : Ref atNext (numeralLaw Addition.Three) :=
  .there (Numeric.shift .num (.there (.there (.there
    (Numeric.shift .num lawAtInit)))))

theorem advancedGraph (law : Fact start advanceF cap) :
    D atNext (product param (succ Addition.last) (plus (times param Addition.last) param)) (cap+45) := by
  have u : Fact scope advanceF (cap+6) :=
    ((liftFact ((liftFact (law.weaken _)).weaken _)).weaken _).weaken _
  have f : Fact atNext advanceF (cap+24) :=
    ((liftFact (u.weaken _)).weaken _).enlarge le_rfl (by omega)
  have l := low
  have m : atNext.length ≤ 100 := by decide +kernel
  have a : Good atNext (nu param) 0 := assume (.there (.there (.there (.there .here))))
  have b : Good atNext (nu pivot) 0 := assume (.there (.there (.there .here)))
  have c : Good atNext (nu Addition.last) 400 := by
    apply (((Guards.down nextLaw Addition.last pivot).mp b).mp smaller).enlarge <;> omega
  have d : Good atNext (nu (times param Addition.last)) 1000 := by
    apply (((Guards.mul nextLaw param Addition.last).mp a).mp c).enlarge <;> omega
  have w : Good atNext (nu (plus (times param Addition.last) param)) 1100 := by
    apply (((Guards.add nextLaw (times param Addition.last) param).mp d).mp a).enlarge <;> omega
  exact advanceBySum f addAtNext param Addition.last (times param Addition.last)
    (a.enlarge le_rfl (by omega)) (c.enlarge le_rfl (by omega))
    (d.enlarge le_rfl (by omega))
    (((Guards.successor nextLaw Addition.last).mp c).enlarge (by omega) (by omega))
    (w.enlarge le_rfl (by omega))
    ((Link.Accept.successorNumeral .here nextLaw m).enlarge (by omega) (by omega))
    (prior.enlarge le_rfl (by omega))

theorem nextCase (law : Fact start advanceF cap) :
    D atNext (predAt.weakenFree Kind.num) (cap+48) := by
  have e : Root.Eqn atNext pivot (succ Addition.last) 0 := (Deduction.hyp .here).enlarge (by decide) le_rfl
  have s := output (Root.sym (Root.mulSucc param Addition.last)) (advancedGraph law) (by decide)
  have u := input (Root.sym e) s (by decide)
  have f := Root.sym (Root.mulRight param e)
  rw [predAt,productLift]
  exact (output f u (by decide)).enlarge le_rfl (by omega)

end Q5Bounds.Frontend.SetProof.GroundMatrix.Terms.Multiplication
end
