import Q5Bounds.Q5.Lower.Frontend.CodeSiteComparisonPositive
import Q5Bounds.Q5.Lower.Frontend.CodeSiteTagBook

/-! # The two tests that refer to the same arithmetic matrix

An alleged discrepancy can choose its own finite search limit. The value
in register one is the old input, so both tests begin from precisely the
slots used to parse the request.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename three)
open GraphKit (depth depth_rename)
open MatrixEval (P E)
open MatrixEval.Coding (pair)
open MatrixEval.Table (testTerms testFormulas one row)
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open Row.MP.Witness.Reach (Base)
open Row.Rejection.Trail (Stage Fits Small initial start done)
open Row.Rejection.Probe.Calc (Tree)
open Strong (Pf pad carry ap get)
open private Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {g : Fin n → Fin m} {X x r y w L l c M Z a i h b T D U v s j B : Fin n}

open MatrixEval.RejectRoot.Numeric (bad combined missing)
open Row.Rejection (searchSmall)
open Row.Rejection
open Row.Recognize (rejectAt)
open MatrixEval.RejectPath.Unary (full)

def inner := (Trail.initial.push 9).push 10
def split (X x r w L : Fin n) : Fin 5 → Fin n := Fin.cases r (Fin.cases x (three L w X))

theorem noReport (no : Pf Γ ((rejectAt X).imp .bot) 24)
    (nw : Pf Γ (number w) 512) (nL : Pf Γ (number L) 512)
    (h : Fits Γ (Trail.initial.view (three L w X) MatrixEval.reject) d) :
    Pf Γ .bot (max d 512+73) := by
  have small : depth (rejectAt X) ≤ 2^245 := by
    rw [rejectAt,depth_rename]
    exact searchSmall
  have report := Trail.search nw nL h
  exact pad (ap no (report small)) (by omega)

theorem noMismatch (no : Pf Γ ((rejectAt X).imp .bot) 24)
    (nw : Pf Γ (number w) 512) (nL : Pf Γ (number L) 512)
    (h : Fits Γ (Trail.initial.view (three L w X) MatrixEval.compareRoot) d) :
    Pf Γ .bot (max d 512+75) := by
  have g := Stage.right (u:=Trail.initial) (f:=three L w X)
    (q:=MatrixEval.compareRoot) combined h
  exact pad (noReport no nw nL g) (by omega)

def equation := P.eq (.var 1) (pair (.var 9) (.var 10))

private theorem splitEq (A : Base Γ) (nX : AddSeed.Pf Γ (number X) 512)
    (nx : AddSeed.Pf Γ (number x) 512) (nr : AddSeed.Pf Γ (number r) 512)
    (e : AddSeed.Pf Γ (pairF x r X) 48) :
    Fits Γ (inner.view (split X x r w L) equation) (2^230) := by
  have left : Tree Γ inner.slots (split X x r w L) inner.reg (.var 1) X 0 :=
    .reg ⟨.there (.there (.there (.there .here))),rfl,rfl⟩ nX
  have right : Tree Γ inner.slots (split X x r w L) inner.reg (pair (.var 9) (.var 10)) X 1 :=
    .node nX e (.reg ⟨.there .here,rfl,rfl⟩ nx) (.reg ⟨.here,rfl,rfl⟩ nr)
  exact Tree.checkEq (t:=inner) A left right
    (AddSeed.pad (A.facts.data.basis.env.refl X) (by decide)) (by decide) (by decide)

theorem noMissing (A : Base Γ) (no : Pf Γ ((rejectAt X).imp .bot) 24)
    (nw : Pf Γ (number w) 512) (nL : Pf Γ (number L) 512)
    (nX : AddSeed.Pf Γ (number X) 512) (nx : AddSeed.Pf Γ (number x) 512)
    (nr : AddSeed.Pf Γ (number r) 512) (e : AddSeed.Pf Γ (pairF x r X) 48)
    (sx : Small Γ L x (2^230)) (sr : Small Γ L r (2^230))
    (h : Fits Γ (inner.view (split X x r w L) missing) d) :
    Pf Γ .bot (max d (2^230)+232) := by
  have l := start L w X
  have t := Stage.both (u:=inner) (f:=split X x r w L) (p:=equation) (q:=missing)
    (splitEq (L:=L) (w:=w) A nX nx nr e) h
  have u := Stage.pick (j:=10) (p:=.both equation missing) (l.push x 9) sr t
  have v := Stage.pick (j:=9) (p:=.ex 10 (.both equation missing)) l sx u
  have z := Stage.right (u:=Trail.initial) (f:=three L w X) (q:=bad) full v
  have b := Stage.left (u:=Trail.initial) (f:=three L w X) (p:=combined)
    MatrixEval.compareRoot z
  exact pad (noReport no nw nL b) (by omega)

end Q5Bounds.Frontend.SetProof.Prepared.Comparison
end
