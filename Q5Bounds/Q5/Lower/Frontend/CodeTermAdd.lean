import Q5Bounds.Q5.Lower.Frontend.CodeTermCases

/-! # Universal addition law from seed, advancement and uniqueness of set iteration -/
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

open private Root.hasPred Root.predecessor from Q5Bounds.Q5.Lower.Frontend.CodeComponent
open private Root.Eqn Root.sym from Q5Bounds.Q5.Lower.Frontend.CodeArithmetic
open Line.CheckChild (assume)

abbrev rankLimit := 2^244
abbrev heightLimit := 2^248

private theorem choose {p q P : Form F} (r : formulaRank P ≤ 900)
    (j : formulaRank p = 0) (k : formulaRank q = 0)
    (x : Deduction Γ (p.disj q) 16 1)
    (y : D (p::Γ) P (cap+41)) (z : D (q::Γ) P (cap+52)) :
    Deduction Γ P rankLimit rankLimit := by
  obtain ⟨a,ar,ah⟩ := x
  obtain ⟨b,br,bh⟩ := y
  obtain ⟨c,cr,ch⟩ := z
  have lo : cap+10000 ≤ rankLimit := by decide
  refine ⟨a.orE b c,?_,?_⟩
  · simp only [Proof.orE,Proof.rank,formulaRank]; omega
  · simp only [Proof.orE,Proof.height]; omega

theorem split (h : Laws) : Deduction scope predAt rankLimit rankLimit := by
  let c := Formula.equal pivot (succ last)
  have r : formulaRank predAt ≤ 900 := graphRank .add ..
  have a : Deduction before predAt cap (cap+52) := by
    apply (Deduction.exE (b:=c) (q:=predAt) (Deduction.hyp .here) (nextCase h.advance)).enlarge
    · have l := low
      have rc : formulaRank c = 0 := rfl
      omega
    · omega
  exact choose r rfl rfl (Root.predecessor (Γ:=scope) .here) (zeroCase h.seed) a

abbrev doubleScope := guard (name (F:=Two) .here) :: liftHyps .num init
abbrev tripleScope := guard (name (F:=Three) .here) :: liftHyps .num doubleScope
abbrev result := plus param pivot
abbrev canonical := sum param pivot result
abbrev candidate := sum param pivot last
abbrev eqn : Form Three := .equal last result

private theorem byIndex {Δ : Assumptions One} {P : Form Two} (r : formulaRank P ≤ 900)
    (w : Ref Δ (numeralLaw One)) (len : Δ.length ≤ 100)
    (s : Deduction (Numeric.hypotheses Δ P) P rankLimit rankLimit) :
    Deduction (guard (name .here) :: liftHyps .num Δ) P heightLimit heightLimit := by
  have l : 10000 ≤ rankLimit := by decide
  have a := Numeric.allIndices (P:=P) (by omega) w s
  let p : Form Two := (guard (name .here)).imp P
  have b : Deduction (liftHyps .num Δ) p (heightLimit-3) (heightLimit-3) := by
    obtain ⟨u,ur,uh⟩ := a
    refine ⟨Proof.allEHere (p:=p) (u.lift .num),?_,?_⟩
    · erw [rank_allEHere,rank_lift]
      apply max_le (ur.trans (by decide +kernel))
      have lo : 10000 ≤ heightLimit := by decide
      simp only [p,formulaRank,rank_guard]; omega
    · erw [height_allEHere,height_lift]
      have m : rankLimit+2*One.length+100+164+2 ≤ heightLimit-3 := by decide +kernel
      omega
  apply ((b.weaken _).mp (Deduction.hyp .here)).enlarge <;> decide

private theorem atIndex (h : Laws) :
    Deduction doubleScope predAt heightLimit heightLimit :=
  byIndex (graphRank .add first second (nu (plus first second)))
    (.there (Numeric.shift .num Link.Accept.law)) (by decide +kernel) (split h)

theorem canonicalGraph (h : Laws) :
    Deduction tripleScope canonical heightLimit (heightLimit+2) := by
  have t := (atIndex h).lift .num
  rw [predAt,sumLift] at t
  exact t.weaken _

private def lastLaw : Ref tripleScope (numeralLaw Three) :=
  .there (Numeric.shift .num (.there (Numeric.shift .num (.there (Numeric.shift .num Link.Accept.law)))))

private theorem functional (h : Laws) :
    D (candidate::canonical::tripleScope) (nameEquality (nu last) (nu result)) (cap+42) := by
  have a : Fact init uniqueF (cap+2) := (liftFact h.unique).weaken _
  have b : Fact doubleScope uniqueF (cap+4) := (liftFact a).weaken _
  have c : Fact tripleScope uniqueF (cap+6) := (liftFact b).weaken _
  have f := Guards.add lastLaw param pivot
  have g : Good tripleScope (nu result) 1000 := by
    have lo := low
    have m : tripleScope.length ≤ 100 := by decide +kernel
    apply ((f.mp (.hyp (.there (.there .here)))).mp (.hyp (.there .here))).enlarge <;> omega
  have l := low
  have u : Fact (candidate::canonical::tripleScope) uniqueF (cap+32) :=
    ((c.weaken _).weaken _).enlarge le_rfl (by omega)
  apply getUnique u param pivot last result
  · exact assume (.there (.there (.there (.there .here))))
  · exact assume (.there (.there (.there .here)))
  · exact assume (.there (.there .here))
  · exact ((g.weaken _).weaken _).enlarge le_rfl (by omega)
  · exact assume .here
  · exact assume (.there .here)

private theorem reflected (h : Laws) :
    D (candidate::canonical::tripleScope) eqn (cap+43) := by
  have q := ((Reflection.carry .num ((Reflection.carry .num
    ((Reflection.carry .num Reflection.atStart).weaken (guard (name .here)))).weaken
    (guard (name .here)))).weaken (guard (name .here)))
  have z := Reflection.applyAt ((q.weaken canonical).weaken candidate) (by decide) last result
  have l := low
  have m : tripleScope.length ≤ 100 := by decide +kernel
  have b : Good tripleScope (nu result) 1000 := by
    have f := Guards.add lastLaw param pivot
    apply ((f.mp (.hyp (.there (.there .here)))).mp (.hyp (.there .here))).enlarge <;> omega
  apply (((z.mp (.hyp (.there (.there .here)))).mp ((b.weaken _).weaken _)).mp
    (functional h)).enlarge <;> omega

private theorem reverse :
    D (eqn::canonical::tripleScope) candidate 5 := by
  have e : Root.Eqn (eqn::canonical::tripleScope) last result 0 :=
    (Deduction.hyp .here).enlarge (by decide) le_rfl
  have p : D (eqn::canonical::tripleScope) canonical 0 := assume (.there .here)
  exact (output (Root.sym e) p (by decide)).enlarge le_rfl (by decide)

abbrev both := (candidate.imp eqn).conj (eqn.imp candidate)

private theorem assemble {A B C : Form F} (ra : formulaRank A ≤ 900)
    (rb : formulaRank B ≤ 900) (rc : formulaRank C = 0)
    (proofA : Deduction Γ A heightLimit (heightLimit+2))
    (l : D (B::A::Γ) C (cap+43)) (r : D (C::A::Γ) B 5) :
    Deduction Γ ((B.imp C).conj (C.imp B)) heightLimit (heightLimit+8) := by
  have lo : cap+10000 ≤ heightLimit := by decide
  apply (proofA.cut (l.intro.andI r.intro)).enlarge
  · simp only [formulaRank]; omega
  · omega

private theorem price {A B : Form F} (a : formulaRank A ≤ 900) (b : formulaRank B = 0) :
    formulaRank ((A.imp B).conj (B.imp A)) ≤ 1024 := by
  simp only [formulaRank]; omega

theorem atTriple (h : Laws) :
    Deduction tripleScope both heightLimit (heightLimit+8) := by
  have a : formulaRank candidate ≤ 900 := graphRank .add ..
  have b : formulaRank canonical ≤ 900 := graphRank .add ..
  have c : formulaRank eqn = 0 := rfl
  exact assemble b a c (canonicalGraph h) (reflected h) reverse

private theorem closeAll {P : Form Three} (r : formulaRank P ≤ 1024)
    (body : Deduction tripleScope P heightLimit (heightLimit+8)) :
    Deduction start ((((guard (nu param)).imp ((guard (nu pivot)).imp
      ((guard (nu last)).imp P))).forallFreeTop Kind.num).forallFreeTop Kind.num
        |>.forallFreeTop Kind.num) budget budget := by
  have l : heightLimit+10000 ≤ budget := by decide
  apply body.intro.intro.intro.allI.allI.allI.enlarge
  · simp only [formulaRank,rank_guard,formulaRank_all,formulaRank_weaken]
    omega
  · omega

theorem closed (h : Laws) : Closed .add := by
  have r : formulaRank candidate ≤ 900 := graphRank .add ..
  have c : formulaRank eqn = 0 := rfl
  have p : formulaRank both ≤ 1024 := price r c
  exact closeAll p (atTriple h)

end Q5Bounds.Frontend.SetProof.GroundMatrix.Terms.Addition
end
