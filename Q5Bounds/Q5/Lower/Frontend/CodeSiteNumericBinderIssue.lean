import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericRestTests

/-! # The two bounded quantifier rows of the numerical verifier -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Rest
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open Item1SchemaChallenge (sig)
open CodeInduction Row.Rejection
open Strong (Pf K pad ap carry)
open SetArithmetic (rename three)
open GraphKit (depth)
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open Trail (Stage Fits Small)
open Probe.Calc (Tree)
open Row.Rejection.Flag (Register)
open MatrixEval (E P Op)
open DecoderArithmetic.Values (num)
open Prepared.Tag.Scheme (labelAt pairAt litTree)
open private Line.rename_ex Line.rename_and Line.rename_plus Line.rename_prod
  Line.rename_num Line.rename_pair Line.rename_number from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private renameId from Q5Bounds.Q5.Lower.Frontend.CodeSetBlock
variable {n m : Nat} {Γ : List (HF.Formula n)} {C : SortContext sig}
    {t : Stage C m} {f : Fin m → Fin n} {good : HF.Formula 1}
    {W L l M v c a b x y z h r w i j : Fin n}

open MatrixEval (exCode allCode)
open MatrixEval.Table (binder someChild allChildren one)
open MatrixEval.Coding (pair)

def binderBranch (every : Bool) (value : E) : P :=
  if every then allChildren value else someChild value

def binderResult (every : Bool) : P :=
  MatrixEval.Table.out (.both
    (MatrixEval.Table.t (.var 5) (pair (.lit 0) (pair (.lit 0) (.var 7))) (.var 9))
    (.both (.imp (MatrixEval.Table.yes (.var 8)) (binderBranch every one))
      (.imp (.neg (MatrixEval.Table.yes (.var 8))) (binderBranch (!every) (.lit 0)))))

/-- The signed child check is invoked *after* the common row has been
opened. The two numerals here are the ones used to construct the code. -/
def EmitBinder : Prop :=
  ∀ {n m : Nat} {Γ : List (HF.Formula n)} {C : SortContext sig}
    {t : Stage C m} {f : Fin m → Fin n} {good : HF.Formula 1}
    {W L l M v c x y a b z w : Fin n} (every : Bool),
    Frame Γ good W L l M v c t f →
    Register t f 5 x → Register t f 6 y → Register t f 7 a → Register t f 8 b →
    AddSeed.Pf Γ (number x) 0 → AddSeed.Pf Γ (number y) 0 →
    AddSeed.Pf Γ (number a) 0 → AddSeed.Pf Γ (number b) 0 →
    AddSeed.Pf Γ (number z) 0 → AddSeed.Pf Γ (numeralF z 0) 0 →
    AddSeed.Pf Γ (number w) 0 → AddSeed.Pf Γ (numeralF w 1) 0 →
    Pf Γ (bindResult every W x y a b z w) 2201 →
    Fits Γ (t.view f (binderResult every)) (2^237)

theorem signsMap (g : Fin n → Fin m) (every : Bool) (W y a b z w i : Fin n) :
    rename g (signs every W y a b z w i) = signs every (g W) (g y) (g a)
      (g b) (g z) (g w) (g i) := by
  cases every <;>
    simp only [signs,children,child,Bool.not_true,Bool.not_false,if_true,
      Bool.false_eq_true,if_false,Line.rename_ex,Line.rename_and,Line.rename_pair,
      Line.rename_number,entryMap,rename] <;> rfl

theorem bindMap (g : Fin n → Fin m) (every : Bool) (W x y a b z w : Fin n) :
    rename g (bindResult every W x y a b z w) = bindResult every (g W) (g x) (g y) (g a)
      (g b) (g z) (g w) := by
  simp only [bindResult,Line.rename_ex,Line.rename_and,Line.rename_pair,entryMap,signsMap]
  rfl

namespace Quantifier

def goal (every : Bool) (code : E) : P :=
  .imp (MatrixEval.Table.f code (.var 7) (.var 8)) (binderResult every)

theorem issue (emit : EmitBinder) (every : Bool) (B : Frame Γ good W L l M v c t f)
    (rx : Register t f 5 x) (ry : Register t f 6 y)
    (ra : Register t f 7 a) (rb : Register t f 8 b)
    (nx : AddSeed.Pf Γ (number x) 0) (ny : AddSeed.Pf Γ (number y) 0)
    (na : AddSeed.Pf Γ (number a) 0) (nb : AddSeed.Pf Γ (number b) 0)
    (nz : AddSeed.Pf Γ (number z) 0) (zero : AddSeed.Pf Γ (numeralF z 0) 0)
    (nw : AddSeed.Pf Γ (number w) 0) (one : AddSeed.Pf Γ (numeralF w 1) 0)
    {code : E} (root : Tree Γ t.slots f t.reg code i 17) (safe : Probe.Calc.avoids 11 code)
    (rule : Pf Γ ((entryF 1 W i a b).imp (bindResult every W x y a b z w)) 2200) :
    Fits Γ (t.view f (goal every code)) (2^238) := by
  have ta : Tree Γ t.slots f t.reg (.var 7) a 17 := .reg ra (AddSeed.pad na (by decide))
  have tb : Tree Γ t.slots f t.reg (.var 8) b 17 := .reg rb (AddSeed.pad nb (by decide))
  refine Fits.pad (B.require (d:=2^237) (by decide : 1 ≤ 1) root ta tb safe
    (by decide : 7 ≠ 11) (by decide : 8 ≠ 11) ?_) (by decide)
  intro Ω e prem
  have use := carry e rule
  rw [renameId] at use
  exact emit every (B.map e) rx ry ra rb (num e nx) (num e ny) (num e na) (num e nb)
    (num e nz) (Index.liftNum e zero) (num e nw) (Index.liftNum e one) (ap use prem)

end Quantifier
end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Rest
end
