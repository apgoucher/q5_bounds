import Q5Bounds.Q5.Lower.Frontend.CodeCalibrate
import Q5Bounds.Q5.Lower.Frontend.Domain
import Q5Bounds.Q5.Lower.Frontend.CodeLinkAcceptBase

/-! # Guarding arithmetic on arbitrary number terms

Discharge the numeral law before substitution. In particular the
successor rule can now be applied to a compound term. -/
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

abbrev I (x : Num F) : Form F := guard (nu x)

theorem rankI (x : Num F) : formulaRank (I x) = 11 := rank_guard _

inductive Op where
  | add
  | mul

def Op.eval (op : Op) (a b : Num F) : Num F :=
  match op with
  | .add => plus a b
  | .mul => times a b

abbrev one : Ctx := [.num]
abbrev two : Ctx := [.num,.num]
abbrev first : Num two := number (.there .here)
abbrev second : Num two := number .here

def closedAt (op : Op) (x y : Num F) := (I x).imp ((I y).imp (I (op.eval x y)))

def statement (op : Op) : Form two := (numeralLaw two).imp (closedAt op first second)

private theorem applyLaw {G : Ctx} (p : Form G)
    (h : Deduction [] ((numeralLaw G).imp p) k d) (N : Ref Γ (numeralLaw F))
    (σ : Actual G F) : Deduction Γ (inst p σ) k (d+2+Γ.length) := by
  obtain ⟨t,r,a⟩ := h
  have u : Deduction Γ (((numeralLaw G).imp p).substituteFree σ) k (d+1+Γ.length) := by
    refine ⟨(t.subst σ).useLemma,?_,?_⟩
    · rw [rank_useLemma,Proof.rank]
      exact r
    · rw [height_useLemma,Proof.height]
      omega
  change Deduction Γ ((numeralLaw F).imp (inst p σ)) _ _ at u
  exact (u.mp (Deduction.hyp N)).enlarge (by omega) (by omega)

private theorem unary :
    Deduction [] ((numeralLaw one).imp
      ((I (number .here)).imp (I (succ (number .here))))) 256 192 := by
  let Δ : Assumptions one := [I (number .here), numeralLaw one]
  have a := Calibrate.guard_succ (Γ:=Δ) .here (.there .here) .here
  apply a.intro.intro.enlarge <;> decide +kernel

theorem successor (N : Ref Γ (numeralLaw F)) (x : Num F) :
    Deduction Γ ((I x).imp (I (succ x))) 256 (194+Γ.length) := by
  let σ : Actual one F := VariableSubstitution.cons x VariableSubstitution.empty
  have h := applyLaw _ unary N σ
  have e : inst ((I (number (F:=one) .here)).imp (I (succ (number .here)))) σ =
      (I x).imp (I (succ x)) :=
    congrArg₂ Formula.imp (subst_guard (name .here) σ)
      (subst_guard (nu (succ (number .here))) σ)
  exact e ▸ h

theorem specialize {op : Op} (h : Deduction [] (statement op) k d)
    (N : Ref Γ (numeralLaw F)) (x y : Num F) :
    Deduction Γ (closedAt op x y) k (d+2+Γ.length) := by
  let σ : Actual two F := VariableSubstitution.cons y
    (VariableSubstitution.cons x VariableSubstitution.empty)
  have e : inst (closedAt op first second) σ = closedAt op x y := by
    have u : (nu (op.eval first second)).substituteMapped VariableSubstitution.boundId σ =
        nu (op.eval x y) := by cases op <;> rfl
    exact congrArg₂ Formula.imp (subst_guard (nu first) σ)
      (congrArg₂ Formula.imp (subst_guard (nu second) σ)
        ((subst_guard (nu (op.eval first second)) σ).trans (congrArg guard u)))
  rw [← e]
  exact applyLaw (closedAt op first second) h N σ

open private Root.Eqn Root.sym Root.trans Root.liftRight Root.mulRight
  Root.addZero Root.addSucc Root.mulZero Root.mulSucc
  from Q5Bounds.Q5.Lower.Frontend.CodeArithmetic
open private Root.hasPred Root.predecessor from Q5Bounds.Q5.Lower.Frontend.CodeComponent

namespace Step

abbrev initial : Assumptions one := [I (number .here), numeralLaw one]
abbrev prop (op : Op) : Form two := I (op.eval first second)
abbrev scope (op : Op) := Numeric.hypotheses initial (prop op)
abbrev atZero (op : Op) := Formula.equal second zero :: scope op
abbrev three : Ctx := .num :: two
abbrev x : Num three := number (.there (.there .here))
abbrev i : Num three := number (.there .here)
abbrev j : Num three := number .here
abbrev before (op : Op) := Root.hasPred .here :: scope op
abbrev atNext (op : Op) := Formula.equal i (succ j) :: liftHyps .num (before op)

variable (op : Op)

def law : Ref (atNext op) (numeralLaw three) :=
  .there (.there (.there (.there (.there .here))))

def parameter : Ref (atNext op) (I x) := .there (.there (.there (.there .here)))

private theorem smaller : Deduction (atNext op) (numLess j i) 32 10 := by
  have e : Root.Eqn (atNext op) i (succ j) 0 := (Deduction.hyp .here).enlarge (by decide) le_rfl
  let p := (numLess (number (F:=.num :: three) (.there .here)) top).abstractFreeTop
  have m : Deduction (atNext op) (p.instantiateTop (succ j)) 8 8 := Root.ltSucc j
  apply ((Root.sym e).eqSubstBound p m).enlarge <;> decide +kernel

theorem prior : Deduction (atNext op) (I (op.eval x j)) 32 11 := by
  let p := (numLess j i).imp (Numeric.keep .num (prop op))
  have t : Ref (before op) (p.forallFreeTop Kind.num) := .there .here
  have use : Deduction (liftHyps .num (before op)) p 32 2 := by
    let u : Proof (before op) (p.forallFreeTop Kind.num) := .hyp t
    refine ⟨Proof.allEHere (p:=p) (u.lift .num),?_,?_⟩
    · erw [rank_allEHere,rank_lift]
      have r : u.rank = 0 := rfl
      rw [r]
      have e : formulaRank p = max 0 (formulaRank (Numeric.keep .num (prop op)) + 1) + 1 := rfl
      rw [e,Numeric.keep_rank,prop,rankI]
      decide
    · rw [height_allEHere,height_lift]
      exact le_rfl
  have e : Numeric.keep .num (prop op) = I (op.eval x j) := by cases op <;> rfl
  rw [← e]
  exact (use.weaken _).mp (smaller op)

private theorem move {x y : Num F} (e : Root.Eqn Γ x y 6)
    (a : Deduction Γ (I x) k d) :
    Deduction Γ (I y) (max k 16) (max d 7 + 1) := by
  let p : Form (.num :: F) := I (number .here)
  have atValue (z : Num F) : p.instantiateFreeTop z = I z :=
    subst_guard (name .here) (VariableSubstitution.instantiateFreeTop z)
  rw [← atValue y]
  rw [← atValue x] at a
  obtain ⟨t,r,h⟩ := e
  obtain ⟨u,s,l⟩ := a
  refine ⟨t.eqSubst p u,?_,?_⟩
  · rw [rank_eqSubst]
    have q : formulaRank p = 11 := rankI _
    omega
  · rw [height_eqSubst]
    omega

def baseValue (op : Op) : Num two := match op with
  | .add => first
  | .mul => zero

def advance (op : Op) : Num three := match op with
  | .add => succ (plus x j)
  | .mul => plus (times x j) x

private theorem baseEq : Root.Eqn (atZero op) (baseValue op) (op.eval first second) 6 := by
  have e : Root.Eqn (atZero op) second zero 0 := (Deduction.hyp .here).enlarge (by decide) le_rfl
  cases op
  · exact (Root.sym (Root.trans (Root.liftRight first e) (Root.addZero first))).enlarge
      le_rfl (by decide)
  · exact (Root.sym (Root.trans (Root.mulRight first e) (Root.mulZero first))).enlarge
      le_rfl (by decide)

private theorem advanceEq : Root.Eqn (atNext op) (advance op) (op.eval x i) 6 := by
  have e : Root.Eqn (atNext op) i (succ j) 0 := (Deduction.hyp .here).enlarge (by decide) le_rfl
  cases op
  · exact Root.sym (Root.trans (Root.liftRight x e) (Root.addSucc x j))
  · exact Root.sym (Root.trans (Root.mulRight x e) (Root.mulSucc x j))

theorem zeroCase : Deduction (atZero op) (prop op) 256 256 := by
  have h : Deduction (atZero op) (I (baseValue op)) 256 192 := by
    cases op
    · exact (Deduction.hyp (.there (.there (.there .here)))).enlarge
        (by decide) (by decide)
    · apply (Calibrate.guard_zero (.there (.there (.there (.there .here))))).enlarge <;>
        decide +kernel
  exact (move (baseEq op) h).enlarge (by decide) (by decide)

theorem nextCase (h : Deduction (atNext op) (I (advance op)) k d) :
    Deduction (atNext op) ((prop op).weakenFree Kind.num) (max k 16) (max d 7 + 1) := by
  have e : (prop op).weakenFree Kind.num = I (op.eval x i) := by cases op <;> rfl
  rw [e]
  exact move (advanceEq op) h

end Step

open private Numeric.shift from Q5Bounds.Q5.Lower.Frontend.CodeAll

namespace Step

private theorem split (op : Op) (lo : 256 ≤ k)
    (next : Deduction (atNext op) ((prop op).weakenFree Kind.num) k k) :
    Deduction (scope op) (prop op) (k+16) (k+16) := by
  let c := Formula.equal i (succ j)
  have rank : formulaRank (prop op) = 11 := rankI _
  have s : Deduction (before op) (prop op) k (k+4) := by
    apply (Deduction.exE (b:=c) (q:=prop op) (.hyp .here) next).enlarge
    · have r : formulaRank c = 0 := rfl
      omega
    · omega
  obtain ⟨p,pr,ph⟩ := Root.predecessor (Γ:=scope op) .here
  obtain ⟨a,ar,ah⟩ := zeroCase op
  obtain ⟨b,br,bh⟩ := s
  refine ⟨p.orE a b,?_,?_⟩
  · have l : formulaRank (Root.hasPred (F:=two) .here) = 0 := rfl
    simp only [Proof.orE,Proof.rank,formulaRank,l,rank]
    omega
  · simp only [Proof.orE,Proof.height]
    omega

theorem close (op : Op) (lo : 256 ≤ k)
    (next : Deduction (atNext op) ((prop op).weakenFree Kind.num) k k) :
    Deduction [] (statement op) (k+191) (k+191) := by
  have rp : formulaRank (prop op) = 11 := rankI _
  have a := Numeric.allIndices (Γ:=initial) (P:=prop op)
    (show formulaRank (prop op) ≤ k+16 by omega) (.there .here) (split op lo next)
  let p : Form two := (I second).imp (prop op)
  have b : Deduction (liftHyps .num initial) p (k+182) (k+186) := by
    obtain ⟨u,r,h⟩ := a
    refine ⟨Proof.allEHere (p:=p) (u.lift .num),?_,?_⟩
    · erw [rank_allEHere,rank_lift]
      have e : formulaRank p = 13 := by unfold p; rw [formulaRank,rankI,rp]; decide
      change u.rank ≤ k + 16 + 2*1 + 164 at r
      omega
    · erw [height_allEHere,height_lift]
      change u.height ≤ k + 16 + 2*1 + 2 + 164 at h
      omega
  have c : Deduction (I second :: liftHyps .num initial) (prop op) (k+182) (k+188) := by
    exact ((b.weaken _).mp (Deduction.hyp .here)).enlarge (by omega) (by omega)
  change Deduction [] ((numeralLaw two).imp ((I first).imp ((I second).imp (prop op)))) _ _
  have u : Deduction [I second,I first,numeralLaw two] (prop op) (k+182) (k+188) := c
  apply u.intro.intro.intro.enlarge
  · have a : formulaRank (numeralLaw two) ≤ 32 := by decide +kernel
    simp only [formulaRank,rankI,rp]
    omega
  · omega

end Step

theorem sum : Deduction [] (statement .add) 512 512 := by
  have a := (successor (Step.law .add) (plus Step.x Step.j)).mp (Step.prior .add)
  have t := Step.nextCase .add a
  exact (Step.close .add (k:=256) le_rfl (t.enlarge (by decide) (by decide))).enlarge
    (by decide) (by decide)

theorem add (N : Ref Γ (numeralLaw F)) (x y : Num F) :
    Deduction Γ ((I x).imp ((I y).imp (I (plus x y)))) 512 (514+Γ.length) :=
  specialize sum N x y

theorem product : Deduction [] (statement .mul) 768 768 := by
  have a := (add (Step.law .mul) (times Step.x Step.j) Step.x).mp (Step.prior .mul)
  have t := Step.nextCase .mul (a.mp (Deduction.hyp (Step.parameter .mul)))
  exact (Step.close .mul (k:=544) (by decide) (t.enlarge (by decide) (by decide))).enlarge
    (by decide) (by decide)

theorem mul (N : Ref Γ (numeralLaw F)) (x y : Num F) :
    Deduction Γ ((I x).imp ((I y).imp (I (times x y)))) 768 (770+Γ.length) :=
  specialize product N x y

open ForcedFinish

def closure (op : Op) (F : Ctx) : Form F :=
  ((closedAt op (number (F:=.num :: .num :: F) (.there .here))
    (number .here)).forallFreeTop Kind.num).forallFreeTop Kind.num

private theorem startLaw (op : Op) (room : 256 ≤ k) (h : Deduction [] (statement op) k k) :
    Deduction start (closure op base) k (k+16) := by
  let Γ := liftHyps .num (liftHyps .num start)
  have n : Ref Γ (numeralLaw _) := Numeric.shift .num (Numeric.shift .num Link.Accept.law)
  let a := number (F:=.num :: .num :: base) (.there .here)
  let b := number (F:=.num :: .num :: base) .here
  have u := specialize h n a b
  apply u.allI.allI.enlarge
  · rw [formulaRank_all]
    simp only [closedAt,formulaRank,rankI]
    omega
  · have len : Γ.length = 12 := of_decide_eq_true rfl
    omega

theorem addAtStart : Deduction start (closure .add base) 512 528 :=
  startLaw .add (by decide) sum

theorem mulAtStart : Deduction start (closure .mul base) 768 784 :=
  startLaw .mul (by decide) product

end Q5Bounds.Frontend.SetProof.GroundMatrix.Guards
end
