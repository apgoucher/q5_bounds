import Q5Bounds.Q5.Lower.Frontend.CodeGroundGuard
import Q5Bounds.Q5.Lower.Frontend.CodeLinkNatural
import Q5Bounds.Q5.Lower.Frontend.CodePositiveOmega
import Q5Bounds.Q5.Lower.Frontend.CodeQuotMerge

/-! # The order tests stay in the accessible numerical cut

The difference witness in strict comparison lies below the right
argument. Downward closure therefore covers both explicit bounded
quantifiers and the hidden existential of strict comparison. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GroundMatrix.Guards
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open CodeInduction
open Root (Num zero succ plus times)
open RawEventualStage (numeralLaw)
open RawAccessibleNames (guard)
open Proof

variable {F : Ctx} {Γ : Assumptions F} {k d : Nat}

open private applyLaw from Q5Bounds.Q5.Lower.Frontend.CodeGroundGuard
open private Root.Eqn Root.sym Root.trans Root.comm Root.liftSucc Root.addSucc
  from Q5Bounds.Q5.Lower.Frontend.CodeArithmetic
open private Numeric.shift from Q5Bounds.Q5.Lower.Frontend.CodeAll

private def downAt (x y : Num F) := (I y).imp ((Root.lt x y).imp (I x))

private theorem downLaw :
    Deduction [] ((numeralLaw two).imp (downAt first second)) 256 256 := by
  let Δ : Assumptions two := [numLess first second, I second, numeralLaw two]
  have t := cutDown (Γ:=Δ) (.there .here) .here (.there (.there .here)) (.there .here)
    (Deduction.hyp .here)
  apply t.intro.intro.intro.enlarge <;> decide +kernel

theorem down (N : Ref Γ (numeralLaw F)) (x y : Num F) :
    Deduction Γ ((I y).imp ((Root.lt x y).imp (I x))) 256 (258+Γ.length) := by
  let σ : Actual two F := VariableSubstitution.cons y
    (VariableSubstitution.cons x VariableSubstitution.empty)
  have t := applyLaw _ downLaw N σ
  have e : inst (downAt first second) σ = (I y).imp ((Root.lt x y).imp (I x)) :=
    congrArg₂ Formula.imp (subst_guard (nu second) σ)
      (congrArg₂ Formula.imp (show inst (Root.lt first second) σ = Root.lt x y by rfl)
        (subst_guard (nu first) σ))
  exact e ▸ t

theorem difference (a u b : Num F) :
    Deduction Γ ((Formula.equal (plus a (succ u)) b).imp (Root.lt u b)) 16 (Γ.length+64) := by
  let Δ := Formula.equal (plus a (succ u)) b :: Γ
  have t : Root.Eqn Δ (plus a (succ u)) b 0 :=
    (Deduction.hyp .here).enlarge (by decide) le_rfl
  have e := Root.trans (Root.addSucc u a) (Root.trans (Root.liftSucc (Root.comm u a))
    (Root.trans (Root.sym (Root.addSucc a u)) t))
  have f : Root.Eqn Δ (plus u (succ a)) b (Γ.length+60) := by
    apply e.enlarge le_rfl
    simp only [Δ,List.length_cons]
    omega
  have g : Deduction Δ (Root.lt u b) 16 (Γ.length+61) := by
    unfold Root.lt
    refine Deduction.exIBound (k:=16) _ a ?_
    simpa [plus,succ] using! f
  apply g.intro.enlarge
  · change max 16 (max 0 (0+1)+1) ≤ 16
    decide
  · omega

open ForcedFinish

def downStatement (F : Ctx) : Form F :=
  ((downAt (number (F:=.num :: .num :: F) (.there .here)) (number .here)).forallFreeTop
    Kind.num).forallFreeTop Kind.num

theorem downAtStart : Deduction start (downStatement base) 256 272 := by
  let Γ := liftHyps .num (liftHyps .num start)
  have n : Ref Γ (numeralLaw _) := Numeric.shift .num (Numeric.shift .num Link.Accept.law)
  have h := down n (number (.there .here)) (number .here)
  apply h.allI.allI.enlarge <;> decide +kernel

def gap (a u b : Num F) := (Formula.equal (plus a (succ u)) b).imp (Root.lt u b)

def gapStatement (F : Ctx) : Form F :=
  (((gap (number (F:=.num :: .num :: .num :: F) (.there (.there .here)))
     (number (.there .here)) (number .here)).forallFreeTop Kind.num).forallFreeTop Kind.num).forallFreeTop
     Kind.num

theorem gapAtStart : Deduction start (gapStatement base) 16 79 := by
  let Γ := liftHyps .num (liftHyps .num (liftHyps .num start))
  have h := difference (Γ:=Γ) (number (.there (.there .here))) (number (.there .here)) (number .here)
  apply h.allI.allI.allI.enlarge <;> decide +kernel

def successorStatement (F : Ctx) : Form F :=
  ((I (number (F:=.num :: F) .here)).imp (I (succ (number .here)))).forallFreeTop Kind.num

theorem succAtStart : Deduction start (successorStatement base) 256 207 := by
  have n := Numeric.shift .num Link.Accept.law
  have h := successor n (number .here)
  apply h.allI.enlarge <;> decide +kernel

theorem zeroAtStart : Deduction start (I zero) 178 210 := by
  apply (Calibrate.guard_zero Link.Accept.law).enlarge <;> decide +kernel

/-! ## The set-theoretic number predicate for guarded numerals -/

open ForcedFinish
open RawMemberRepresentative (quotientMember)
open private Link.Accept.memberRank from Q5Bounds.Q5.Lower.Frontend.CodeLinkAcceptBase
open private Line.Gen.close from Q5Bounds.Q5.Lower.Frontend.CodeLineGen
open private Line.Ground.readAll from Q5Bounds.Q5.Lower.Frontend.CodeForceImpIntro
open private LaverWA0.VonNeumannArithmetic.inductiveSet from Q5Bounds.Theory.VonNeumannArithmetic

private theorem inductive_eq (v : Fin 1 → Raw F) :
    Line.read (LaverWA0.VonNeumannArithmetic.inductiveSet 0) (Link.Accept.push v) =
      Positive.closed top := by
  have e : LaverWA0.VonNeumannArithmetic.inductiveSet (0 : Fin 2) =
      SetArithmetic.rename (fun _ => 0) (LaverWA0.VonNeumannArithmetic.inductiveSet (0 : Fin 1)) :=
    rfl
  rw [e,Line.read_rename]
  rfl

private theorem closedRank (u : Raw F) : formulaRank (Positive.closed u) ≤ 16384 :=
  (Line.read_rank _ _).trans (by decide +kernel)

private def everyIndex (F : Ctx) : Form (.raw :: F) :=
  Numeric.valid (F:=.raw :: F)
    (quotientMember (name .here) (.fvar (.there .here)))

private theorem indexRank (F : Ctx) : formulaRank (everyIndex F) ≤ 64 :=
  (Numeric.valid_rank _).trans
    ((Nat.add_le_add_right (Link.Accept.Rep.qrank _ _) 14).trans (by decide))

private theorem atClass : Deduction start
    (Line.Gen.every (Positive.closed top) (everyIndex base)) 67000 67003 := by
  have N : Ref Link.Accept.classScope (numeralLaw _) :=
    .there (.there (Numeric.shift .raw Link.Accept.law))
  have b := Link.Accept.Natural.membershipStep Quot.Input.transferAtSetup
  have h := Numeric.allIndices (P:=Link.Accept.belongs)
    (Link.Accept.memberRank.trans (by decide)) N b
  have r : formulaRank (Line.Gen.every (Positive.closed top) (everyIndex base)) ≤ 67000 := by
    have c := closedRank (top : Raw (.raw :: base))
    have t := indexRank base
    simp only [Line.Gen.every,formulaRank_all,formulaRank,rank_guard]
    omega
  apply Line.Gen.close r
  unfold Link.Accept.classScope Link.Accept.bind at h
  rw [inductive_eq] at h
  have a : Link.Accept.belongs = quotientMember (name .here) (.fvar (.there .here)) := by
    rw [Link.Accept.belongs,Line.read_ambient]
    rfl
  rw [a] at h
  exact h.enlarge (by decide +kernel) (by decide +kernel)

abbrev nextScope := .num :: base

private theorem shiftClass (F : Ctx) :
    (Line.Gen.every (Positive.closed top) (everyIndex F)).weakenFree Kind.num =
      Line.Gen.every (Positive.closed top) (everyIndex (.num :: F)) := by
  rw [Line.Gen.every,weaken_forall,Line.Gen.every]
  apply congrArg (Formula.forallFreeTop (σ:=language) Kind.raw)
  let ρ : VariableRenaming (.raw :: F) (.raw :: .num :: F) :=
    VariableRenaming.lift (VariableRenaming.weaken Kind.num)
  let σ : Actual (.raw :: F) (.raw :: .num :: F) := VariableSubstitution.of_renaming ρ
  have g : (guard (top : Raw (.raw :: F))).renameFree ρ = guard top := by
    rw [show (guard (top : Raw (.raw :: F))).renameFree ρ = inst (guard top) σ from
      (Formula.substituteMapped_of_renaming _ _).symm,subst_guard]
    rfl
  have a : (Positive.closed (top : Raw (.raw :: F))).renameFree ρ = Positive.closed top := by
    rw [show (Positive.closed (top : Raw (.raw :: F))).renameFree ρ =
      inst (Positive.closed top) σ from (Formula.substituteMapped_of_renaming _ _).symm,
      Positive.closed, Positive.closed,Line.read_ambient,Line.read_ambient,
      Source.Forcing.Realize.Critical.Local.substAmbient]
    rfl
  have n : (everyIndex F).renameFree ρ = everyIndex (.num :: F) := by
    unfold everyIndex Numeric.valid
    rw [rename_forall]
    apply congrArg (Formula.forallFreeTop (σ:=language) Kind.num)
    let τ : Actual (.num :: .raw :: F) (.num :: .raw :: .num :: F) :=
      VariableSubstitution.of_renaming (VariableRenaming.lift ρ)
    simp only [Formula.renameFree,Renaming.free,Formula.rename]
    rw [← Formula.substituteMapped_of_renaming]
    exact congrArg₂ Formula.imp (subst_guard (name .here) τ)
      (subst_quotientMember (name .here) (.fvar (.there .here)) τ)
  exact congrArg₂ Formula.imp g (congrArg₂ Formula.imp a n)

private theorem freshClass : Deduction (liftHyps .num start)
    (Line.Gen.every (Positive.closed top) (everyIndex nextScope)) 67000 67004 := by
  have h := atClass.lift .num
  rw [shiftClass] at h
  exact h

private theorem underClass :
    Deduction (Positive.closed top :: guard top ::
       liftHyps .raw (guard (name .here) :: liftHyps .num start))
      (quotientMember (name (.there .here)) top) 67000 67016 := by
  let p : Form (.raw :: nextScope) :=
    (guard top).imp ((Positive.closed top).imp (everyIndex nextScope))
  let Γ := guard (name .here) :: liftHyps .num start
  let Δ := Positive.closed top :: guard top :: liftHyps .raw Γ
  have m : Deduction Γ (p.forallFreeTop Kind.raw) 67000 67005 := freshClass.weaken _
  have u : Deduction (liftHyps .raw Γ) p 67000 67007 := by
    obtain ⟨d,r,t⟩ := m
    refine ⟨Proof.allEHere (p:=p) (d.lift .raw),?_,?_⟩
    · erw [rank_allEHere,rank_lift]
      have c := closedRank (top : Raw (.raw :: nextScope))
      have z := indexRank nextScope
      simp only [p,formulaRank,rank_guard]
      omega
    · erw [height_allEHere,height_lift]
      omega
  have a : Deduction Δ (everyIndex nextScope) 67000 67011 :=
    (((u.weaken _).mp (.hyp .here)).weaken _).mp (.hyp .here)
  let b : Form (.num :: .raw :: nextScope) :=
    (guard (name .here)).imp (quotientMember (name .here) (.fvar (.there .here)))
  have v := Deduction.allE (b:=b) a (number (.there .here))
  have g : Deduction Δ (guard (name (.there .here))) 0 0 :=
    .hyp (.there (.there .here))
  apply (Deduction.mp (p:=guard (name (.there .here)))
    (q:=quotientMember (name (.there .here)) top) v g).enlarge
  · have t := Link.Accept.Rep.qrank (name (F:=.num :: .raw :: nextScope) .here)
      (.fvar (.there .here))
    simp only [b,formulaRank,rank_guard]
    omega
  · decide

def naturalLaw (F : Ctx) : Form F :=
  ((guard (name (F:=.num :: F) .here)).imp (Positive.natural (name .here))).forallFreeTop Kind.num

theorem naturalAtStart : Deduction start (naturalLaw base) 67000 67021 := by
  have h : Positive.natural (name (F:=nextScope) .here) =
      Line.Gen.every (Positive.closed top) (quotientMember (name (.there .here)) top) := by
    rw [Positive.natural,VonNeumannArithmetic.number,Line.Ground.readAll]
    change Line.Gen.every (Line.read (LaverWA0.VonNeumannArithmetic.inductiveSet 0) (Link.Accept.push (fun _ : Fin 1 => name .here)))
      (Line.read (.mem 1 0) (Link.Accept.push (fun _ : Fin 1 => name .here))) = _
    rw [inductive_eq,Line.read_ambient]
    rfl
  have a : formulaRank (Positive.natural (name (F:=nextScope) .here)) ≤ 16384 :=
    (Line.read_rank _ _).trans (by decide +kernel)
  have u : Deduction (guard (name .here) :: liftHyps .num start)
      (Positive.natural (name .here)) 67000 67019 := by
    rw [h] at a ⊢
    exact Line.Gen.close (a.trans (by decide)) underClass
  apply u.intro.allI.enlarge _ le_rfl
  simp only [formulaRank,rank_guard]
  omega

end Q5Bounds.Frontend.SetProof.GroundMatrix.Guards
end
