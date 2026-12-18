import Q5Bounds.Q5.Lower.RejectPath
import Q5Bounds.Q5.Lower.RejectRoot
import Q5Bounds.Q5.Lower.TheoryCheck

/-! # The theory-axiom tag in the arithmetic checker

Closed axioms are matched by traversing a fixed term built from pairs.
The two infinite schemas use their own finite rejection table. -/
namespace Q5Bounds.Q5.Lower.MatrixEval.RejectPath.TheoryCode
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open WholenessProof (lang separation collection pureSentence choice)
open CodePair (join join_eq)
open LineCode (formula term args)
open Coding (pair num)

open private Q5Bounds.Q5.Lower.MatrixEval.RejectRoot.fixed
  Q5Bounds.Q5.Lower.MatrixEval.RejectRoot.read_fixed
  from Q5Bounds.Q5.Lower.RejectRoot
open private Q5Bounds.Q5.Lower.MatrixEval.RejectPath.Pattern.eval_read
  from Q5Bounds.Q5.Lower.RejectPatterns

variable {L n b t f p k u : Nat}

private def matchesCode (s : Sentence lang) : P :=
  let z := E.lit 0
  .eq (.var 10) ((Q5Bounds.Q5.Lower.MatrixEval.RejectRoot.fixed s).read z z z z)

private theorem matchesCode_iff (s : Sentence lang) (ρ : Nat → Nat) :
    (matchesCode s).limited L ρ ↔ ρ 10 = formula s := by
  simp only [matchesCode,P.limited,Q5Bounds.Q5.Lower.MatrixEval.RejectPath.Pattern.eval_read,Q5Bounds.Q5.Lower.MatrixEval.RejectRoot.read_fixed,E.eval]

private def coreList : List PureZFCore.Axiom :=
  [.extensionality,.pairing,.union,.powerSet,.infinity,.foundation]

private def anyCore : List PureZFCore.Axiom → P
  | [] => .lt (.lit 0) (.lit 0)
  | a::as => .either (matchesCode (pureSentence (PureZFCore.sentence a))) (anyCore as)

private theorem core_iff (as : List PureZFCore.Axiom) (ρ : Nat → Nat) :
    (anyCore as).limited L ρ ↔ ∃ a ∈ as, ρ 10 = formula (pureSentence (PureZFCore.sentence a)) := by
  induction as with
  | nil => simp [anyCore,P.limited,E.eval]
  | cons a as ih =>
    simp only [anyCore,P.limited,matchesCode_iff,ih,List.mem_cons,or_and_right,exists_or,
      exists_eq_left]

def fixed : P := .either (anyCore coreList)
  (.either (matchesCode choice) (matchesCode superhugeSentence))

private theorem fixed_iff (ρ : Nat → Nat) :
    fixed.limited L ρ ↔ FixedAxiom (ρ 10) := by
  have every (a : PureZFCore.Axiom) : a ∈ coreList := by cases a <;> simp [coreList]
  simp only [fixed,P.limited,core_iff,matchesCode_iff,every,true_and,FixedAxiom]

def bad : P :=
  .both (.eq (.var 7) (.lit 27))
    (.either (.neg (.eq (.var 8) (.lit 0)))
      (.ex 9 (.ex 10 (.both (.eq (.var 6) (pair (E.var 9) (.var 10)))
        (.both (.neg fixed) missing)))))

theorem bad_iff (ρ : Nat → Nat) :
    bad.limited L ρ ↔ ρ 7 = 27 ∧
      (ρ 8 ≠ 0 ∨ ∃ i, i < L ∧ ∃ p, p < L ∧ ρ 6 = join i p ∧ ¬FixedAxiom p ∧ Missing L p) := by
  simp only [bad,P.limited,fixed_iff,missing_iff]
  rfl

theorem safe : Safe ZFCsuperhuge bad := by
  intro F a D L ρ node fields hit
  obtain ⟨tag,fail⟩ := (bad_iff ρ).mp hit
  have e := node.symm.trans fields
  cases D <;> rw [ProofCode.tree,join_eq,join_eq] at e
  case logical_axiom ax =>
    have : ProofCode.tag ax < 27 := by cases ax <;> simp [ProofCode.tag]
    omega
  case theory_axiom h =>
    rcases fail with u | ⟨i,_,p,_,head,hf,hs⟩
    · exact u e.2.2.symm
    have eq := (join_eq.mp (e.1.trans head)).2
    have ok : Accepted p := by
      rw [← eq,fromSentence]
      exact (accepted_iff _).mpr ⟨_,h,rfl⟩
    exact ok.elim hf (fun g => protected_schema g hs)
  all_goals omega

end Q5Bounds.Q5.Lower.MatrixEval.RejectPath.TheoryCode
