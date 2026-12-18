import Q5Bounds.Q5.Lower.Frontend.CodeTermArithmetic

/-! # Numerical equality substitutions in the set graph -/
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

open private Q5Bounds.Frontend.SetProof.GroundMatrix.Terms.substGraph
  from Q5Bounds.Q5.Lower.Frontend.CodeTermClosed
open private Reflection.erase from Q5Bounds.Q5.Lower.Frontend.CodeGroundReflection
open private Root.Eqn Root.sym Root.addZero Root.addSucc
  from Q5Bounds.Q5.Lower.Frontend.CodeArithmetic
open private Root.hasPred Root.predecessor from Q5Bounds.Q5.Lower.Frontend.CodeComponent

theorem sumMap {J : Ctx} (r t c : Num F) (τ : Actual F J) :
    inst (sum r t c) τ = sum (r.substituteMapped VariableSubstitution.boundId τ)
      (t.substituteMapped VariableSubstitution.boundId τ)
      (c.substituteMapped VariableSubstitution.boundId τ) :=
  Q5Bounds.Frontend.SetProof.GroundMatrix.Terms.substGraph .add r t c τ

private theorem replaceAt (P : Form (.num::F)) (small : formulaRank P ≤ 900)
    {a b : Num F} (h : Deduction Γ (.equal a b) k e) (g : D Γ (P.instantiateFreeTop a) d)
    (k₀ : k ≤ cap) :
    D Γ (P.instantiateFreeTop b) (max d (e+1)+1) := by
  obtain ⟨q,qr,qh⟩ := h
  obtain ⟨t,tr,th⟩ := g
  refine ⟨q.eqSubst P t,?_,?_⟩
  · rw [rank_eqSubst]
    have lo : 4096 ≤ cap := by decide
    omega
  · rw [height_eqSubst]; omega

theorem output {r t c z : Num F} (h : Deduction Γ (.equal c z) k e) (g : D Γ (sum r t c) d)
    (k₀ : k ≤ cap) : D Γ (sum r t z) (max d (e+1)+1) := by
  let p := sum (r.weakenFree Kind.num) (t.weakenFree Kind.num) (number .here)
  have atArg (x : Num F) : p.instantiateFreeTop x = sum r t x := by
    change inst p (VariableSubstitution.instantiateFreeTop x) = _
    unfold p
    rw [sumMap,Reflection.erase,Reflection.erase]
    rfl
  rw [← atArg c] at g
  rw [← atArg z]
  exact replaceAt p (graphRank .add ..) h g k₀

theorem input {r t c z : Num F} (h : Deduction Γ (.equal t z) k e) (g : D Γ (sum r t c) d)
    (k₀ : k ≤ cap) : D Γ (sum r z c) (max d (e+1)+1) := by
  let p := sum (r.weakenFree Kind.num) (number .here) (c.weakenFree Kind.num)
  have atArg (x : Num F) : p.instantiateFreeTop x = sum r x c := by
    change inst p (VariableSubstitution.instantiateFreeTop x) = _
    unfold p
    rw [sumMap,Reflection.erase,Reflection.erase]
    rfl
  rw [← atArg t] at g
  rw [← atArg z]
  exact replaceAt p (graphRank .add ..) h g k₀

theorem sumLift (r t c : Num F) :
    (sum r t c).weakenFree Kind.num =
      sum (r.weakenFree Kind.num) (t.weakenFree Kind.num) (c.weakenFree Kind.num) := by
  rw [Line.Gen.wk,sumMap]
  have wk (u : Num F) : u.substituteMapped VariableSubstitution.boundId
      (VariableSubstitution.of_renaming (VariableRenaming.weaken Kind.num)) =
      u.weakenFree Kind.num :=
    Term.substituteMapped_of_renaming (sourceFree := F) (targetFree := .num :: F)
      (VariableRenaming.weaken Kind.num) u
  rw [wk,wk,wk]

abbrev One : Ctx := .num :: base
abbrev Two : Ctx := .num :: One
abbrev Three : Ctx := .num :: Two
abbrev first : Num Two := number (.there .here)
abbrev second : Num Two := number .here
abbrev param : Num Three := number (.there (.there .here))
abbrev pivot : Num Three := number (.there .here)
abbrev last : Num Three := number .here
abbrev init := guard (name (F:=One) .here) :: liftHyps .num start
abbrev predAt := sum first second (plus first second)
abbrev scope := Numeric.hypotheses init predAt
abbrev atZero := Formula.equal second zero :: scope
abbrev before := Root.hasPred .here :: scope
abbrev atNext := Formula.equal pivot (succ last) :: liftHyps .num before

theorem low : 100000 ≤ cap := by decide

theorem smaller : D atNext (numLess last pivot) 10 := by
  have e : Root.Eqn atNext pivot (succ last) 0 := (Deduction.hyp .here).enlarge (by decide) le_rfl
  let p := (numLess (number (F:=.num :: Three) (.there .here)) top).abstractFreeTop
  have m : Deduction atNext (p.instantiateTop (succ last)) 8 8 := Root.ltSucc last
  apply ((Root.sym e).eqSubstBound p m).enlarge <;> decide +kernel

theorem kept : Numeric.keep .num predAt = sum param last (plus param last) := by
  unfold Numeric.keep
  rw [show predAt.renameFree (VariableRenaming.lift (VariableRenaming.weaken Kind.num)) =
      inst predAt (VariableSubstitution.of_renaming (VariableRenaming.lift
        (VariableRenaming.weaken Kind.num))) from (Formula.substituteMapped_of_renaming _ _).symm,
      sumMap]
  rfl

theorem fresh {P : Form (.num::F)} (u : D Γ (P.forallFreeTop Kind.num) d)
    (r : formulaRank P ≤ 90000) :
    D (liftHyps .num Γ) P (d+2) := by
  obtain ⟨q,qr,qh⟩ := u
  refine ⟨Proof.allEHere (p:=P) (q.lift .num),?_,?_⟩
  · erw [rank_allEHere,rank_lift]
    have z := low
    omega
  · erw [height_allEHere,height_lift]
    omega

theorem openedPrior {Δ : Assumptions Two} {P : Form Two}
    (rank : formulaRank P ≤ 900) (t : Ref Δ (Numeric.previous P)) :
    D (liftHyps .num Δ) ((numLess last pivot).imp (Numeric.keep .num P)) 2 := by
  have y : D Δ (Numeric.previous P) 0 := Line.CheckChild.assume t
  unfold Numeric.previous at y
  apply fresh y
  change max 0 (formulaRank (Numeric.keep .num P) + 1) + 1 ≤ 90000
  rw [Numeric.keep_rank]
  omega

theorem beforePrior : D (liftHyps .num before) ((numLess last pivot).imp (Numeric.keep .num predAt)) 2 :=
  openedPrior (graphRank .add first second (nu (plus first second))) (.there .here)

theorem prior : D atNext (sum param last (plus param last)) 11 := by
  have u : D atNext (Numeric.keep .num predAt) 11 :=
    ((beforePrior.weaken _).mp smaller).enlarge (max_le le_rfl le_rfl) le_rfl
  exact Eq.mp (congrArg (fun a => D atNext a 11) kept) u

end Q5Bounds.Frontend.SetProof.GroundMatrix.Terms.Addition
end
