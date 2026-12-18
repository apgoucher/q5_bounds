import Q5Bounds.Q5.Lower.Frontend.CodeTermMulRules

/-! # Equality and predecessor instantiation in the multiplication graph -/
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

open private Q5Bounds.Frontend.SetProof.GroundMatrix.Terms.substGraph
  from Q5Bounds.Q5.Lower.Frontend.CodeTermClosed
open private Reflection.erase from Q5Bounds.Q5.Lower.Frontend.CodeGroundReflection
open private Root.Eqn Root.sym Root.mulZero Root.mulSucc Root.mulRight
  from Q5Bounds.Q5.Lower.Frontend.CodeArithmetic
open private Root.hasPred Root.predecessor from Q5Bounds.Q5.Lower.Frontend.CodeComponent
open Addition (One Two first second param pivot cap D Good Fact liftFact
  fresh low openedPrior rankLimit heightLimit)
open private Addition.replaceAt from Q5Bounds.Q5.Lower.Frontend.CodeTermNative
open Line.CheckChild (assume)

private abbrev opGraph (op : Guards.Op) (r t c : Num F) := graph3 op r t (nu c)

private theorem opMap (op : Guards.Op) {J : Ctx} (r t c : Num F) (τ : Actual F J) :
    inst (opGraph op r t c) τ = opGraph op (r.substituteMapped VariableSubstitution.boundId τ)
      (t.substituteMapped VariableSubstitution.boundId τ)
      (c.substituteMapped VariableSubstitution.boundId τ) :=
  Q5Bounds.Frontend.SetProof.GroundMatrix.Terms.substGraph op r t c τ

private theorem outputOp (op : Guards.Op) {r t c z : Num F} (h : Deduction Γ (.equal c z) k e) (g : D Γ (opGraph op r t c) d)
    (k₀ : k ≤ cap) : D Γ (opGraph op r t z) (max d (e+1)+1) := by
  let p := opGraph op (r.weakenFree Kind.num) (t.weakenFree Kind.num) (number .here)
  have atArg (x : Num F) : p.instantiateFreeTop x = opGraph op r t x := by
    change inst p (VariableSubstitution.instantiateFreeTop x) = _
    unfold p
    rw [opMap,Reflection.erase,Reflection.erase]
    rfl
  rw [← atArg c] at g
  rw [← atArg z]
  exact Addition.replaceAt p (graphRank op ..) h g k₀

private theorem inputOp (op : Guards.Op) {r t c z : Num F} (h : Deduction Γ (.equal t z) k e) (g : D Γ (opGraph op r t c) d)
    (k₀ : k ≤ cap) : D Γ (opGraph op r z c) (max d (e+1)+1) := by
  let p := opGraph op (r.weakenFree Kind.num) (number .here) (c.weakenFree Kind.num)
  have atArg (x : Num F) : p.instantiateFreeTop x = opGraph op r x c := by
    change inst p (VariableSubstitution.instantiateFreeTop x) = _
    unfold p
    rw [opMap,Reflection.erase,Reflection.erase]
    rfl
  rw [← atArg t] at g
  rw [← atArg z]
  exact Addition.replaceAt p (graphRank op ..) h g k₀

private theorem opLift (op : Guards.Op) (r t c : Num F) :
    (opGraph op r t c).weakenFree Kind.num =
      opGraph op (r.weakenFree Kind.num) (t.weakenFree Kind.num) (c.weakenFree Kind.num) := by
  rw [Line.Gen.wk,opMap]
  have wk (u : Num F) : u.substituteMapped VariableSubstitution.boundId
      (VariableSubstitution.of_renaming (VariableRenaming.weaken Kind.num)) =
      u.weakenFree Kind.num :=
    Term.substituteMapped_of_renaming (sourceFree := F) (targetFree := .num :: F)
      (VariableRenaming.weaken Kind.num) u
  rw [wk,wk,wk]

theorem output {r t c z : Num F} (h : Deduction Γ (.equal c z) k e) (g : D Γ (product r t c) d)
    (k₀ : k ≤ cap) : D Γ (product r t z) (max d (e+1)+1) :=
  outputOp .mul h g k₀

theorem input {r t c z : Num F} (h : Deduction Γ (.equal t z) k e) (g : D Γ (product r t c) d)
    (k₀ : k ≤ cap) : D Γ (product r z c) (max d (e+1)+1) :=
  inputOp .mul h g k₀

theorem productLift (r t c : Num F) :
    (product r t c).weakenFree Kind.num =
      product (r.weakenFree Kind.num) (t.weakenFree Kind.num) (c.weakenFree Kind.num) :=
  opLift .mul r t c

abbrev withSum := statement .add base :: start
abbrev init := guard (name (F:=One) .here) :: liftHyps .num withSum
abbrev predAt := product first second (times first second)
abbrev scope := Numeric.hypotheses init predAt
abbrev atZero := Formula.equal second zero :: scope
abbrev before := Root.hasPred .here :: scope
abbrev atNext := Formula.equal pivot (succ Addition.last) :: liftHyps .num before

theorem smaller : D atNext (numLess Addition.last pivot) 10 := by
  have e : Root.Eqn atNext pivot (succ Addition.last) 0 := (Deduction.hyp .here).enlarge (by decide) le_rfl
  let p := (numLess (number (F:=.num :: Addition.Three) (.there .here)) top).abstractFreeTop
  have m : Deduction atNext (p.instantiateTop (succ Addition.last)) 8 8 := Root.ltSucc Addition.last
  apply ((Root.sym e).eqSubstBound p m).enlarge <;> decide +kernel

private theorem opKept (op : Guards.Op) :
    Numeric.keep .num (opGraph op first second (times first second)) =
      opGraph op param Addition.last (times param Addition.last) := by
  let p := opGraph op first second (times first second)
  have h : Numeric.keep .num p =
      inst p (VariableSubstitution.of_renaming (VariableRenaming.lift
        (VariableRenaming.weaken Kind.num))) :=
    (Formula.substituteMapped_of_renaming _ _).symm
  unfold p at h
  rw [h,opMap]
  rfl

theorem kept : Numeric.keep .num predAt = product param Addition.last (times param Addition.last) := opKept .mul

theorem beforePrior : D (liftHyps .num before) ((numLess Addition.last pivot).imp (Numeric.keep .num predAt)) 2 :=
  openedPrior (graphRank .mul first second (nu (times first second))) (.there .here)

theorem prior : D atNext (product param Addition.last (times param Addition.last)) 11 := by
  have u : D atNext (Numeric.keep .num predAt) 11 :=
    ((beforePrior.weaken _).mp smaller).enlarge (max_le le_rfl le_rfl) le_rfl
  exact Eq.mp (congrArg (fun a => D atNext a 11) kept) u

end Q5Bounds.Frontend.SetProof.GroundMatrix.Terms.Multiplication
end
