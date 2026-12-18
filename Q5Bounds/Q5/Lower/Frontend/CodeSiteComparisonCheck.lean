import Q5Bounds.Q5.Lower.Frontend.CodeSiteComparisonPositive

/-! # From a positive evaluation table to the actual search predicate

The matrix code replaces register one. First save the complete input
in register three. Check the original pair against that saved value
before overwriting register three with the table certificate.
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

def opened := ((Row.Rejection.Trail.initial.push 3).push 2).push 1
def scan := ((opened.push 2).push 3).push 4

def inputs (X x r w L : Fin n) : Fin 6 → Fin n :=
  Fin.cases x (Fin.cases r (Fin.cases X (three L w X)))

def cells (X x r w L l c M : Fin n) : Fin 9 → Fin n :=
  Fin.cases M (Fin.cases c (Fin.cases l (inputs X x r w L)))

theorem openedLimit (X x r w L : Fin n) : opened.Limit (inputs X x r w L) L :=
  (((start L w X).push X 3).push r 2).push x 1

theorem scanLimit (X x r w L l c M : Fin n) : scan.Limit (cells X x r w L l c M) L :=
  (((openedLimit X x r w L).push l 2).push c 3).push M 4

def success := MatrixEval.Table.f (.var 1) (pair (.var 0) (.lit 0)) one

def tests := P.both testTerms (.both testFormulas success)

theorem accept (sl : Small Γ L l (2^230)) (sc : Small Γ L c (2^230))
    (sm : Small Γ L M (2^230))
    (ready : Fits Γ (scan.view (cells X x r w L l c M) tests) d) :
    Fits Γ (opened.view (inputs X x r w L) MatrixEval.Table.accept) (max d (2^230)+180) := by
  have lim := openedLimit X x r w L
  have t := Stage.pick (j:=4) (p:=tests) ((lim.push l 2).push c 3) sm ready
  have v := Stage.pick (j:=3) (p:=.ex 4 tests) (lim.push l 2) sc t
  exact (Stage.pick (j:=2) (p:=.ex 3 (.ex 4 tests)) lim sl v).pad (by omega)

def header := P.eq (pair (.var 1) (.var 2)) (.var 3)

private theorem pairCheck (A : Base Γ)
    (nX : AddSeed.Pf Γ (number X) 512) (nx : AddSeed.Pf Γ (number x) 512)
    (nr : AddSeed.Pf Γ (number r) 512) (code : AddSeed.Pf Γ (pairF x r X) 48) :
    Fits Γ (opened.view (inputs X x r w L) header) (2^230) := by
  exact Tree.checkEq (t:=opened) (a:=pair (.var 1) (.var 2)) (b:=.var 3) (x:=X) (y:=X) (f:=inputs X x r w L) (j:=1) (k:=0) A
    (.node nX code (.reg ⟨.here,rfl,rfl⟩ nx) (.reg ⟨.there .here,rfl,rfl⟩ nr))
    (.reg ⟨.there (.there .here),rfl,rfl⟩ nX)
    (AddSeed.pad (A.facts.data.basis.env.refl X) (by decide)) (by decide) (by decide)

def first := Row.Rejection.Trail.initial.push 3

def saved (X w L : Fin n) : Fin 4 → Fin n := Fin.cases X (three L w X)

def save := P.eq (.var 3) (.var 1)

private theorem saveCheck (A : Base Γ) (nX : AddSeed.Pf Γ (number X) 512) :
    Fits Γ (first.view (saved X w L) save) (2^230) := by
  have right : Tree Γ first.slots (saved X w L) first.reg (.var 1) X 0 :=
    .reg ⟨.there (.there (.there .here)),rfl,rfl⟩ nX
  have left : Tree Γ first.slots (saved X w L) first.reg (.var 3) X 0 :=
    .reg ⟨.here,rfl,rfl⟩ nX
  exact Tree.checkEq (t:=first) A left right
    (AddSeed.pad (A.facts.data.basis.env.refl X) (by decide)) (by decide) (by decide)

theorem found (A : Base Γ)
    (nX : AddSeed.Pf Γ (number X) 512) (nx : AddSeed.Pf Γ (number x) 512)
    (nr : AddSeed.Pf Γ (number r) 512) (code : AddSeed.Pf Γ (pairF x r X) 48)
    (nw : AddSeed.Pf Γ (number w) 512) (nL : AddSeed.Pf Γ (number L) 512)
    (sx : Small Γ L x (2^230)) (sr : Small Γ L r (2^230)) (sX : Small Γ L X (2^230))
    (ready : Fits Γ (opened.view (inputs X x r w L) MatrixEval.Table.accept) d) :
    Pf Γ (positive X) (max d (2^230)+300) := by
  have h := Stage.both (u:=opened) (f:=inputs X x r w L) (p:=header)
    (q:=MatrixEval.Table.accept) (pairCheck (L:=L) (w:=w) A nX nx nr code) ready
  let tail := P.both header MatrixEval.Table.accept
  have lim := start L w X
  have a := Stage.pick (j:=1) (p:=tail) ((lim.push X 3).push r 2) sx h
  have b := Stage.pick (j:=2) (p:=.ex 1 tail) (lim.push X 3) sr a
  have t := Stage.both (u:=first) (f:=saved X w L)
    (p:=save) (q:=.ex 2 (.ex 1 tail)) (saveCheck (L:=L) (w:=w) A nX) b
  have z := Stage.pick (j:=3) (p:=.both save (.ex 2 (.ex 1 tail))) lim sX t
  have q := Row.Rejection.Trail.search (X:=X) (L:=L) (Z:=w) (p:=.ex 3 (.both save (.ex 2 (.ex 1 tail))))
    (nw.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl)
    (nL.enlarge (by decide) le_rfl) z
  exact pad (q (positiveDepth X)) (by omega)

end Q5Bounds.Frontend.SetProof.Prepared.Comparison
end
